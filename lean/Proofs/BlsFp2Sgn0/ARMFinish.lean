import Proofs.BlsFp2Sgn0.ARMRoute
import Proofs.BlsFpCanonical.ARMReturn

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2SignBit.ARM64 (keeps_readable keeps_writable)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells restoreCode restoreState return_code restored_register savedRegister)
open Crypto.BlsFpCanonical.ARM64 (FrameRestored released release_effect release_aligned)
open Crypto.HMACSHA256 (regionSlice_inside)

variable {base : Word} {c : Invocation base} {a b d e : List InstructionObservation} {mid last : State}

def emitted (s : State) := runDecoded emit s
def finished (s : State) := runDecoded epilogue (emitted s)

theorem Route.emit (r : Route c a b d e mid last) : Emitted last (emitted last) := by
  have read := (scratch_reads r.linked r.stack).first
  have write : last.mem.canWrite (last.readReg64 .x19) 8 = true := by
    rw [r.target, keeps_writable r.linked]
    have out := caller_region_write _ _ c.outputValid c.writeOutput 0 8 (by change 0 + 8 ≤ 8; decide)
    simpa only [BitVec.add_zero] using out
  exact emit_effect last (aligned_stack c last r.stack) read write

theorem Route.released_stack (r : Route c a b d e mid last) :
    (released (emitted last)).sp = (savedFrame c.cpu).base := by
  change (emitted last).sp + 48#64 = _
  rw [r.emit.stack, r.stack, saved_address]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Route.frame_read (r : Route c a b d e mid last) (i : Fin 12) :
    (released (emitted last)).mem.canRead ((released (emitted last)).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [r.released_stack]
  change (emitted last).mem.canRead _ _ = true
  rw [r.emit.result]
  apply canRead_write64
  apply keeps_readable r.linked
  refine caller_region_read _ _ (saved_valid c) (fun p held =>
    c.readStack p (regionSlice_inside _ _ _ c.stackValid (by decide : 224 + 96 ≤ 320) p held)) _ _ ?_
  change 8 * i.val + 8 ≤ 96
  have := i.isLt
  omega

theorem Route.frame_contents (r : Route c a b d e mid last) (i : Fin 12) :
    (released (emitted last)).mem.read64 ((released (emitted last)).sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  rw [r.released_stack, ← r.saved i]
  change (emitted last).mem.read64 _ = _
  apply read64_eq_of_cells
  intro j
  let p := (savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have inside : (savedFrame c.cpu).Contains p := by
    unfold p
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (saved_valid c) _ (by
      change 8 * i.val + j.val < 96
      have := i.isLt
      have := j.isLt
      omega)
  have stack : (stackRegion c.cpu).Contains p := regionSlice_inside _ _ _ c.stackValid
    (by decide : 224 + 96 ≤ 320) p inside
  have out : ¬(outputRegion c.cpu).Contains p := fun held => c.stackOutput p ⟨stack, held⟩
  rw [r.emit.result, r.target]
  exact write64_cells_outside _ _ _ _ (caller_outside_delta _ c.outputValid p out)

theorem Route.return_frame (r : Route c a b d e mid last) :
    FrameRestored c.cpu (emitted last) (finished last) := by
  have aligned : (released (emitted last)).spAligned = true :=
    release_aligned _ (r.released_stack.trans (saved_address c.cpu)) c.frame_aligned
  have state : finished last = restoreState (released (emitted last)) 96#64 := by
    unfold finished
    change runDecoded ([.addSubImm .W64 .ADD .sp .sp 48 false] ++ restoreCode 96#64)
      (emitted last) = _
    rw [Crypto.Poly1305.ARM64.run_append, release_effect, return_code _ _ aligned r.frame_read]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [state]
    exact r.frame_contents 1
  · rw [state]
    change (released (emitted last)).sp + 96#64 = c.cpu.sp
    rw [r.released_stack, saved_address, BitVec.sub_add_cancel]
  · rw [state]
    rfl
  · rw [state]
    rfl
  · intro i
    rw [state, restored_register]
    exact r.frame_contents i

end Crypto.BlsFp2Sgn0.ARM64
