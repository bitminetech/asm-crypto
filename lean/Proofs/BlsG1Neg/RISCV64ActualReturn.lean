import Proofs.BlsG1Neg.RISCV64ActualChild

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsG1Neg (copyRegion disjoint_words_unchanged)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinateRegion coordinate_valid coordinate_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.Poly1305.RISCV64 (execute)

set_option maxRecDepth 8192 in
theorem Invocation.savedWord {base : Addr} (c : Invocation base) (i : Fin 13) :
    (afterFp c.cpu).mem.read64 ((afterFp c.cpu).reg 2#5 + BitVec.ofNat 64 (48 + 8 * i.val)) = c.cpu.reg (savedReg i) := by
  have child := c.childSerial
  have savedValid : (copyRegion (frameBase c.cpu + 48#64) 13).Valid := by simpa [copyRegion, savedRegion] using c.savedValid
  have stageValid : (copyRegion (frameBase c.cpu) 6).Valid := by simpa [copyRegion, stageRegion] using c.stageValid
  have stageApart : (copyRegion (frameBase c.cpu + 48#64) 13).Disjoint (copyRegion (frameBase c.cpu) 6) := by
    intro p both
    apply Crypto.HMACSHA256.regionSlices_disjoint (frameRegion c.cpu) 0 48 48 104 c.frameExtent (by decide) (by change 48 + 104 ≤ 160; decide) p
    exact ⟨by simpa [Crypto.HMACSHA256.regionSlice, frameRegion, copyRegion] using both.2,
      by simpa [Crypto.HMACSHA256.regionSlice, frameRegion, copyRegion] using both.1⟩
  have out (j : Fin 3) : (copyRegion (frameBase c.cpu + 48#64) 13).Disjoint
      (copyRegion (coordinate (destination c.cpu) j) 6) := by
    intro p both
    apply c.frameDestination p
    exact ⟨c.savedInside p (by simpa [savedRegion, copyRegion] using both.1),
      coordinate_inside c.outputExtent j (by simpa [coordinateRegion, copyRegion] using both.2)⟩
  rw [child.2.2.1]
  have index : frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val) =
      frameBase c.cpu + 48#64 + BitVec.ofNat 64 (8 * i.val) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [index, child.1]
  change (Crypto.HMACSHA256.ARM64.writeWords _ _ _ 6).read64 _ = _
  rw [disjoint_words_unchanged _ savedValid (by simpa [copyRegion, coordinateRegion] using coordinate_valid c.outputExtent 1) (out 1) i,
    c.memory_prepared]
  unfold writeCoordinate
  rw [disjoint_words_unchanged _ savedValid stageValid stageApart i,
    disjoint_words_unchanged _ savedValid (by simpa [copyRegion, coordinateRegion, coordinate] using coordinate_valid c.outputExtent 2) (by simpa [coordinate] using out 2) i]
  have xvalid : (copyRegion (destination c.cpu) 6).Valid := by
    simpa [copyRegion, coordinateRegion, coordinate] using coordinate_valid c.outputExtent 0
  have xapart : (copyRegion (frameBase c.cpu + 48#64) 13).Disjoint (copyRegion (destination c.cpu) 6) := by
    simpa [coordinate] using out 0
  rw [disjoint_words_unchanged _ savedValid xvalid xapart i, frameMemory]
  exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)


def complete (s : CPU) := execute afterCall (afterFp s)

private theorem status_frame (s : CPU) : (clearStatus s).reg 2#5 = s.reg 2#5 := by
  change (s.put 10#5 0#64).reg 2#5 = _
  simp (config := {decide := true})

private theorem returned_stack (s : CPU) : (afterFrame s).reg 2#5 = s.reg 2#5 + 160#64 := by
  change ((restoredWords s).put 2#5 (s.reg 2#5 + 160#64)).reg 2#5 = _
  simp (config := {decide := true})

private theorem returned_pc (s : CPU) :
    (afterFrame s).pc = s.mem.read64 (s.reg 2#5 + 48#64) &&& ~~~(1#64) := by
  change s.mem.read64 (s.reg 2#5 + 48#64) &&& (-2#64) = _
  rw [show (-2#64) = ~~~(1#64) by decide +kernel]

set_option maxRecDepth 8192 in
theorem Invocation.finished {base : Addr} (c : Invocation base) :
    (complete c.cpu).reg 10#5 = 0#64 ∧ (complete c.cpu).reg 2#5 = c.cpu.reg 2#5 ∧
    (complete c.cpu).pc = c.cpu.reg 1#5 ∧
    (∀ i : Fin 13, (complete c.cpu).reg (savedReg i) = c.cpu.reg (savedReg i)) ∧
    (complete c.cpu).mem = (afterFp c.cpu).mem := by
  have frame : complete c.cpu = afterFrame (clearStatus (afterFp c.cpu)) := return_effect _
  have clearMem (s : CPU) : (clearStatus s).mem = s.mem := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [frame]; exact return_status _
  · rw [frame, returned_stack, status_frame, c.childSerial.2.2.1]
    exact BitVec.sub_add_cancel _ _
  · rw [frame, returned_pc, clearMem, status_frame]
    have link := c.savedWord 0
    change (afterFp c.cpu).mem.read64 ((afterFp c.cpu).reg 2#5 + 48#64) = c.cpu.reg 1#5 at link
    rw [link, Crypto.Poly1305.RISCV64.align_link _ c.returnAligned]
  · intro i
    rw [frame, saved_register_restored, clearMem, status_frame]
    exact c.savedWord i
  · rw [frame, after_frame_memory, clearMem]

#print axioms Invocation.finished
#print axioms Invocation.savedWord
end Crypto.BlsG1Neg.RISCV64Actual
