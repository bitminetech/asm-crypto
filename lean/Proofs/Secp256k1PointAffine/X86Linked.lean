import Proofs.Secp256k1PointAffine.X86ParentPath
import Proofs.Secp256k1ModPow.X86LinkedFamily
import Proofs.X86_64.LinkedExecution

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.P256.PointLoad.X86_64 (decodeChunk)
open Crypto.X86_64 (Event MemoryEffect ObservedByte ReadsAgree platformState)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (Replay fetch)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

inductive Image where
  | parent
  | leaf (image : Crypto.Secp256k1.ModPow.X86_64.Image)

def powerBase (base : Val) : Val := base + BitVec.ofNat 64 powerOffset

def multiplyBase (base : Val) : Val := base + BitVec.ofNat 64 multiplyOffset

abbrev childFamily := Crypto.Secp256k1.ModPow.X86_64.familyAt

def Image.bytes : Image → List (Array UInt8)
  | .parent => image
  | .leaf child => (childFamily 0).bytes child

def Image.address (base : Val) : Image → Val
  | .parent => base
  | .leaf child => (childFamily (powerBase base)).address child

def Image.decoder : Image → Array UInt8 → Option Instr
  | .parent => decodeChunk
  | .leaf child => (childFamily 0).decoder child

inductive ImageForm : Image → Instr → Prop where
  | parent {i : Instr} (ok : Crypto.BlsFpNeg.X86_64.LocalForm i) : ImageForm .parent i
  | call (disp : Val) : ImageForm .parent ⟨.call (.rel disp), 5⟩
  | leaf {child : Crypto.Secp256k1.ModPow.X86_64.Image} {i : Instr}
      (ok : (childFamily 0).form child i) : ImageForm (.leaf child) i

def Image.observes : Image → Cpu → Instr → Option (List DataAccess)
  | .parent, s, i =>
    match i with
    | ⟨.call (.rel _), 5⟩ => some [⟨true, s.regs.get .rsp - 8#64, 8⟩]
    | _ => Crypto.BlsFpNeg.X86_64.localAccesses s i
  | .leaf child, s, i => (childFamily 0).observes child s i

private theorem observations_overlay (r : Image) (s : Cpu) (m : Mem) (i : Instr) :
    r.observes {s with mem := m} i = r.observes s i := by
  cases r with
  | parent =>
    simp only [Image.observes]
    split <;> first | rfl | exact Crypto.BlsFpNeg.X86_64.localAccesses_overlay _ _ _
  | leaf child => exact (childFamily 0).observes_overlay child s m i

theorem local_observations {i : Instr} (form : Crypto.BlsFpNeg.X86_64.LocalForm i) (s : Cpu) :
    Image.parent.observes s i = Crypto.BlsFpNeg.X86_64.localAccesses s i := by
  cases form with
  | negate sym =>
    subst i
    rfl
  | scalar known =>
    obtain ⟨op, len⟩ := i
    obtain ⟨shape, eq⟩ := known
    change op = shape.op at eq
    subst op
    cases shape <;> rfl

private theorem image_effect {r : Image} {i : Instr} (form : ImageForm r i) (s : Cpu) (other : Mem)
    (data : List DataAccess) (live : s.ms = none) (observed : r.observes s i = some data)
    (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (X86.step i s).mem = effect.apply s.mem ∧ X86.step i {s with mem := other} = {X86.step i s with mem := effect.apply other} := by
  cases form with
  | parent known =>
    rw [local_observations known] at observed
    exact Crypto.BlsFpNeg.X86_64.local_memory_effect i s other data known live observed reads
  | leaf known =>
    exact (childFamily 0).memory_effect known s other data live observed reads
  | call disp =>
    by_cases target : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel (s := s) _ live target, step_call_rel (s := {s with mem := other}) _ live target]
      refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl, rfl⟩
      intro p hit
      change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some data at observed
      obtain rfl := Option.some.inj observed
      exact ⟨_, List.mem_singleton_self _, rfl, hit⟩
    · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [X86.step, Cpu.stopped, live, Cpu.halt, target, MemoryEffect.apply]

private theorem image_platform {r : Image} {i : Instr} (form : ImageForm r i) (s : Cpu) (live : s.ms = none) :
    platformState (X86.step i s) = platformState s := by
  cases form with
  | parent ok => exact ok.platform s live
  | leaf ok => exact (childFamily 0).platform ok s live
  | call disp =>
    by_cases target : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel _ live target]
      rfl
    · simp [X86.step, Cpu.stopped, Cpu.halt, live, target, platformState]

def family (base : Val) : Family Image where
  bytes := Image.bytes
  address := Image.address base
  decoder := Image.decoder
  form := ImageForm
  observes := Image.observes
  observes_overlay := observations_overlay
  memory_effect := image_effect
  platform := image_platform

def parentTrace : List Instr → Cpu → List Event
  | [], _ => []
  | i :: tail, s => (s.rip, i, (Image.parent.observes s i).getD []) :: parentTrace tail (X86.step i s)

theorem parent_trace_exact {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (path : Replay decodeChunk image base a s ops events t) : events = parentTrace ops s := by
  induction path with
  | nil => rfl
  | step _ _ form seen _ _ ih =>
    have same := (local_observations form _).trans seen
    simp only [parentTrace, same, Option.getD_some, ih]

theorem parent_trace_length (ops : List Instr) (s : Cpu) : (parentTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [parentTrace, List.length_cons, ih]

theorem parent_linked {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (path : Replay decodeChunk image base a s ops events t) : LinkedReplay (family base) a s events t := by
  induction path with
  | nil => exact .nil _
  | step live found form seen grants _ later =>
    exact LinkedReplay.step (family := family base) (r := Image.parent) live found (.parent form)
      ((local_observations form _).trans seen) grants later

theorem linked_multiplier (base : Val) : (family base).address (.leaf .multiply) = multiplyBase base := by
  change powerBase base + BitVec.ofNat 64 Crypto.Secp256k1.ModPow.X86_64.multiplierOffset = _
  unfold powerBase multiplyBase
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, nested_offset]

theorem embed_power {base : Val} {a : Authority} {s t : Cpu} {events}
    (run : LinkedReplay (childFamily (powerBase base)) a s events t) :
    LinkedReplay (family base) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after child op data tail live fetched form seen granted rest ih =>
    exact LinkedReplay.step (family := family base) (r := .leaf child) live fetched (.leaf form) seen granted ih

end Crypto.Secp256k1.PointAffine.X86_64
