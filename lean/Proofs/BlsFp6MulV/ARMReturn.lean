import Proofs.BlsFp6MulV.ARMCopyRotation

namespace Crypto.BlsFp6MulV.ARM64

open Crypto.X25519.Add (Word)
open Crypto.BlsFp6Neg (fullRegion)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister read64_eq_of_cells writeWords_word
  writeWords_canRead restored_register)
open Crypto.Poly1305.ARM64 (callerLeave leave_caller releaseLocals)

def complete (s : Arm64.State) := runDecoded (callerLeave 96) (afterCopy s)

structure ABI (s : Arm64.State) : Prop where
  returns : (complete s).pc = s.readReg64 .lr
  sp : (complete s).sp = s.sp
  running : (complete s).status = .Running
  saved : ∀ i : Fin 12, (complete s).readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  memory : (complete s).mem = (afterCopy s).mem

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
attribute [local irreducible] afterCopy afterChild

theorem saved_word (s : Arm64.State) (b : Boundary s) {trace} (c : Child s trace) (r : Rotation s)
    (i : Fin 12) : (afterCopy s).mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) =
      s.readReg64 (savedRegister i.val) := by
  apply Eq.trans (b := (frameMem s 96#64).read64 (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)))
  · apply read64_eq_of_cells
    intro j
    let addr := s.sp - 96#64 + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j.val
    have held : (frame s).Contains addr := by
      change (frame s).Contains ((s.sp - 96#64) + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j.val)
      rw [← frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (frame_valid s b) _
        (by have := i.isLt; have := j.isLt; change 8*i.val + j.val < 96; omega)
    have out : ¬(fullRegion (output s)).Contains addr :=
      fun h => b.stackOutput addr ⟨frame_inside s b addr held,h⟩
    have earlier := slices_disjoint (stack s) 0 144 240 96 b.stackValid (by decide)
      (by change 240+96 ≤ 336; decide) (by decide) (by decide)
    have localDiff := slices_disjoint (stack s) 144 96 240 96 b.stackValid (by decide)
      (by change 240+96 ≤ 336; decide) (by decide) (by decide)
    rw [r.memory]
    exact (rotation_outside _ _ _ _ addr b.outputValid out).trans
      (c.preserves addr (fun h => earlier addr ⟨h,held⟩) (fun h => localDiff addr ⟨h,held⟩))
  · exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

private theorem frame_alignment (sp : Word) (align : sp &&& 15#64 = 0#64) :
    (sp - 96#64) &&& 15#64 = 0#64 := by
  simpa only [BitVec.sub_eq_add_neg] using alignment_add sp (-96#64) align (by decide)

theorem returns (s : Arm64.State) (b : Boundary s) {trace} (c : Child s trace) (r : Rotation s) : ABI s := by
  have sp : (afterCopy s).sp + 96#64 = s.sp - 96#64 := by
    rw [r.stack, temporary]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, show -192#64 + 96#64 = -96#64 by decide]
  have align : (((afterCopy s).sp + (96#12).zeroExtend 64) &&& 15#64 == 0#64) = true := by
    change (((afterCopy s).sp + 96#64) &&& 15#64 == 0#64) = true
    rw [sp]
    exact beq_iff_eq.mpr (frame_alignment s.sp (beq_iff_eq.mp b.stackAligned))
  have readable : ∀ i : Fin 12, (afterCopy s).mem.canRead
      ((afterCopy s).sp + (96#12).zeroExtend 64 + BitVec.ofNat 64 (8*i.val)) 8 = true := by
    intro i
    change (afterCopy s).mem.canRead ((afterCopy s).sp + 96#64 + BitVec.ofNat 64 (8*i.val)) 8 = true
    rw [sp, r.memory]
    unfold copyRotation lowToMiddle middleFromHigh Crypto.BlsFp12Conjugate.copyWords
    apply writeWords_canRead
    apply writeWords_canRead
    apply writeWords_canRead
    apply c.readable
    rw [← frame_base]
    exact window_r b.readStack 240 _ (by have := i.isLt; change 240+8*i.val+8 ≤ 336; omega)
  have restored := leave_caller (afterCopy s) 96 align readable
  have released : (releaseLocals (afterCopy s) 96).sp = s.sp - 96#64 := sp
  have saved (i : Fin 12) : (releaseLocals (afterCopy s) 96).mem.read64
      ((releaseLocals (afterCopy s) 96).sp + BitVec.ofNat 64 (8*i.val)) =
      s.readReg64 (savedRegister i.val) := by
    rw [released]
    exact saved_word s b c r i
  constructor <;> unfold complete <;> rw [restored]
  · exact saved 1
  · change (releaseLocals (afterCopy s) 96).sp + 96#64 = s.sp
    rw [released, BitVec.sub_add_cancel]
  · exact r.live
  · exact fun i => (restored_register _ _ i).trans (saved i)
  · rfl

end Crypto.BlsFp6MulV.ARM64
