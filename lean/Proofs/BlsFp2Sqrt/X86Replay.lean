import Proofs.BlsFp2Sqrt.X86Arguments
import Proofs.X86_64.FieldReplay

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (decodeAt fetch_loaded loaded)

def CodePacket : Nat → List Instr → Prop
  | _, [] => True
  | offset, i :: tail =>
      decodeAt decodeChunk instructionBytes offset = some i ∧ offset < 2 ^ 64 ∧ i ∈ code ∧
      CodePacket (offset + i.len) tail

def checkPacket : Nat → List Instr → Bool
  | _, [] => true
  | offset, i :: tail =>
      decide (decodeAt decodeChunk instructionBytes offset = some i) &&
        decide (offset < 2 ^ 64) && (code.any (fun other => decide (other = i))) &&
        checkPacket (offset + i.len) tail

theorem checked_packet {off : Nat} {ops : List Instr} (checked : checkPacket off ops = true) :
    CodePacket off ops := by
  induction ops generalizing off with
  | nil => trivial
  | cons i tail ih =>
    simp only [checkPacket, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨other, member, same⟩ := List.any_eq_true.mp checked.1.2
    exact ⟨checked.1.1.1, checked.1.1.2, (of_decide_eq_true same) ▸ member, ih checked.2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem capture_packet : CodePacket 0 capture := checked_packet (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5500000 in
theorem call_packet (i : Site) :
    CodePacket (site i).start ((site i).prepare ++ [(site i).call]) := by
  fin_cases i <;> apply checked_packet <;> first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel

def AllowedPacket (base : Val) (authority : Authority) :
    Nat → List Instr → Cpu → List Event → Cpu → Prop
  | _, [], s, events, t => t = s ∧ events = []
  | off, i :: tail, s, events, t =>
      ∃ data remaining, s.rip = base + BitVec.ofNat 64 off ∧ s.ms = none ∧
        wrapperObserves s i = some data ∧ PermittedAccesses authority s i data ∧
        events = (s.rip, i, data) :: remaining ∧
        AllowedPacket base authority (off + i.len) tail (step i s) remaining t

theorem run_packet {base : Val} {authority : Authority} {ops : List Instr} {off : Nat}
    {s t : Cpu} {events : List Event} (record : CodePacket off ops)
    (image : loaded instructionBytes base s) (granted : AllowedPacket base authority off ops s events t)
    (keepCode : ∀ {p : Cpu} {i : Instr} {data : List DataAccess},
      loaded instructionBytes base p → PermittedAccesses authority p i data →
      Form .wrapper i → p.ms = none → wrapperObserves p i = some data →
      loaded instructionBytes base (step i p)) :
    LinkedReplay (family base) authority s events t := by
  induction ops generalizing off s t events with
  | nil =>
    obtain ⟨rfl, rfl⟩ := granted
    exact .nil _
  | cons i tail ih =>
    obtain ⟨valid, fits, present, rest⟩ := record
    obtain ⟨data, later, atPC, live, observed, permissions, rfl, next⟩ := granted
    have instruction := fetch_loaded image atPC fits valid
    have form := wrapper_form present
    have loop := ih rest (keepCode image permissions form live observed) next
    exact .step (r := Image.wrapper) live instruction form observed permissions loop

end Crypto.BlsFp2Sqrt.X86_64
