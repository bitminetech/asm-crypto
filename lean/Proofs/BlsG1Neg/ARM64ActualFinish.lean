import Proofs.BlsG1Neg.ARM64ActualChild
import Proofs.BlsG1Neg.ARM64ActualReturn

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Neg (copyRegion disjoint_words_unchanged)
open Crypto.BlsG1Neg.ARM64 (Word coordinate coordinateRegion coordinate_valid coordinate_inside)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word writeWords_canRead)

attribute [local irreducible] prepared staged called afterFp

set_option maxRecDepth 16384 in
theorem Invocation.returnGrants {base : Word} (c : Invocation base) : ReturnGrants c.cpu (afterFp c.cpu) := by
  have child := c.childSerial
  have p := prefix_effect c.cpu c.prefixGrants
  have cap := capture_effect c.cpu c.stackAligned c.frameAligned c.prefixGrants.frameWrite
  have sv : (copyRegion (c.cpu.sp - 96#64) 12).Valid := by simpa [copyRegion, savedRegion] using c.savedValid
  have stage : (copyRegion (c.cpu.sp - 96#64) 12).Disjoint (copyRegion (c.cpu.sp - 144#64) 6) := by
    intro addr both
    apply Crypto.HMACSHA256.regionSlices_disjoint (frameRegion c.cpu) 0 48 48 96 c.frameValid (by decide) (by change 48 + 96 ≤ 144; decide) addr
    exact ⟨by simpa [← stage_slice, stageRegion, copyRegion] using both.2,
      by simpa [← saved_slice, savedRegion, copyRegion] using both.1⟩
  have out (i : Fin 3) : (copyRegion (c.cpu.sp - 96#64) 12).Disjoint
      (copyRegion (coordinate (c.cpu.readReg64 .x1) i) 6) := by
    intro addr both
    apply c.frameOutput addr
    exact ⟨c.savedInside addr (by simpa [savedRegion, copyRegion] using both.1),
      coordinate_inside c.outputValid i (by simpa [coordinateRegion, copyRegion] using both.2)⟩
  refine ⟨child.2.2.1, ?_, ?_, ?_⟩
  · rw [child.2.2.1]
    have ident : c.cpu.sp - 144#64 + 48#64 = c.cpu.sp - 96#64 := by bv_decide
    rw [ident, c.frameAligned]
    decide
  · intro i
    rw [child.2.2.1, child.1]
    have ident : c.cpu.sp - 144#64 + 48#64 = c.cpu.sp - 96#64 := by bv_decide
    rw [ident]
    apply writeWords_canRead
    rw [← p.memory]
    apply c.readable
    apply caller_region_read _ _ c.savedValid (fun addr hit => c.readFrame addr (c.savedInside addr hit))
    have := i.isLt
    change 8 * i.val + 8 ≤ 96
    omega
  · intro i
    rw [child.2.2.1, child.1]
    have ident : c.cpu.sp - 144#64 + 48#64 = c.cpu.sp - 96#64 := by bv_decide
    rw [ident]
    change (Crypto.HMACSHA256.ARM64.writeWords _ _ _ 6).read64 _ = _
    rw [disjoint_words_unchanged _ sv (by simpa [copyRegion, coordinateRegion, coordinate] using coordinate_valid c.outputValid 1) (by simpa [coordinate] using out 1) i,
      p.stageMemory, disjoint_words_unchanged _ sv (by simpa [copyRegion, stageRegion] using c.stageValid) stage i,
      p.secondMemory, disjoint_words_unchanged _ sv (by simpa [copyRegion, coordinateRegion, coordinate] using coordinate_valid c.outputValid 2) (by simpa [coordinate] using out 2) i,
      p.firstMemory, disjoint_words_unchanged _ sv (by simpa [copyRegion, coordinateRegion, coordinate] using coordinate_valid c.outputValid 0) (by simpa [coordinate] using out 0) i,
      cap.memory, frameMem]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)


set_option maxRecDepth 8192 in
theorem Invocation.finished {base : Word} (c : Invocation base) :
    (complete c.cpu).readReg64 .x0 = 0#64 ∧ (complete c.cpu).pc = c.cpu.readReg64 .lr ∧
    (complete c.cpu).sp = c.cpu.sp ∧ (complete c.cpu).status = .Running ∧
    (complete c.cpu).mem = (afterFp c.cpu).mem ∧
    ∀ i : Fin 12, (complete c.cpu).readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val) := by
  have h := return_effect c.cpu (afterFp c.cpu) c.returnGrants
  simpa only [complete, c.childSerial.2.2.2.1] using h

#print axioms Invocation.finished
#print axioms Invocation.returnGrants
end Crypto.BlsG1Neg.ARM64Actual
