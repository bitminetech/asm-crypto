import Proofs.BlsFp2Sqrt.X86CallState

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded decodeAt)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 16000

theorem fetch_rights {base : Val} (c : Invocation base) {s : Cpu} {off : Nat} {i : Instr}
    (pc : s.rip = base + BitVec.ofNat 64 off) (span : off + i.len ≤ byteLength instructionBytes) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ c.authority.executable p := by
  rintro p ⟨j, fits, rfl⟩
  change j < i.len at fits
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (wrapper_rights c).code _ (by omega)

def nestedReturn (s : Cpu) : Region := regionSlice (frame s) 1008 8

def callAccess (s : Cpu) : DataAccess := ⟨true, s.regs.get .rsp - 8#64, 8⟩

theorem call_stack {base : Val} (c : Invocation base) {s : Cpu}
    (sp : s.regs.get .rsp = (workArea c.cpu).base) (p : Val) (access : DataByte (callAccess s) p) :
    canonical p = true ∧ c.authority.writable p := by
  obtain ⟨i, inside, rfl⟩ := access
  change i < 8 at inside
  have atReturn : s.regs.get .rsp - 8#64 = (nestedReturn c.cpu).base := by
    rw [sp]
    change (frame c.cpu).base + 1016#64 - 8#64 = (frame c.cpu).base + 1008#64
    bv_omega
  have fits : 1008 + 8 ≤ (frame c.cpu).bytes := by change 1008 + 8 ≤ 1264; decide
  have valid := regionSlice_valid (frame c.cpu) 1008 8 (frame_valid c) fits
  have room : (nestedReturn c.cpu).Contains ((nestedReturn c.cpu).base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ valid i inside
  change canonical ((s.regs.get .rsp - 8#64) + BitVec.ofNat 64 i) = true ∧
    c.authority.writable ((s.regs.get .rsp - 8#64) + BitVec.ofNat 64 i)
  rw [atReturn]
  exact c.stackWrite _ (regionSlice_inside _ _ _ (frame_valid c) fits _ room)

set_option maxRecDepth 18000 in
theorem call_decode (i : Site) :
    decodeAt decodeChunk instructionBytes (site i).offset = some (site i).call ∧
      (site i).offset + (site i).call.len ≤ byteLength instructionBytes ∧ (site i).offset < 2 ^ 64 := by
  fin_cases i <;> first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel

theorem direct_call {base : Val} (c : Invocation base) (i : Site) {s : Cpu}
    (image : loaded instructionBytes base s) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (site i).offset)
    (sp : s.regs.get .rsp = (workArea c.cpu).base) :
    LinkedReplay (family base) c.authority s [(s.rip, (site i).call, [callAccess s])] (step (site i).call s) := by
  have observed : wrapperObserves s (site i).call = some [callAccess s] := by
    change wrapperObserves s ⟨.call (.rel _), 5⟩ = _
    rfl
  have form : Form .wrapper (site i).call := by
    unfold CallSite.call
    exact .ordinary (.directCall _ rfl) (by intro r h; cases h) (by intro r q h; cases h)
  have permitted : PermittedAccesses c.authority s (site i).call [callAccess s] := by
    refine ⟨fetch_rights c pc (call_decode i).2.1, ?_⟩
    intro a member p fits
    obtain rfl := List.mem_singleton.mp member
    exact call_stack c sp p fits
  have fetched := fetch_loaded image pc (call_decode i).2.2 (call_decode i).1
  exact .step (family := family base) (r := .wrapper) live fetched form observed permitted (.nil _)

end Crypto.BlsFp2Sqrt.X86_64
