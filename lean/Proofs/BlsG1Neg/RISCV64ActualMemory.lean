import Proofs.BlsG1Neg.RISCV64ActualPrepared
import Proofs.BlsG1Neg.WordOutput

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.Baseline
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Neg (copyRegion copied_words_memory)

attribute [local irreducible] Crypto.Poly1305.RISCV64.execute in
set_option maxRecDepth 8192 in
theorem prepared_memory (s : CPU)
    (srcX : (copyRegion (source s) 6).Valid) (dstX : (copyRegion (destination s) 6).Valid)
    (srcZ : (copyRegion (source s + 96#64) 6).Valid) (dstZ : (copyRegion (destination s + 96#64) 6).Valid)
    (srcY : (copyRegion (source s + 48#64) 6).Valid) (dstY : (copyRegion (frameBase s) 6).Valid)
    (separateX : (copyRegion (source s) 6).Disjoint (copyRegion (destination s) 6))
    (separateZ : (copyRegion (source s + 96#64) 6).Disjoint (copyRegion (destination s + 96#64) 6))
    (separateY : (copyRegion (source s + 48#64) 6).Disjoint (copyRegion (frameBase s) 6)) :
    (prepared s).mem = writeCoordinate
      (writeCoordinate (writeCoordinate (frameMemory s) (source s) (destination s))
        (source s + 96#64) (destination s + 96#64)) (source s + 48#64) (frameBase s) := by
  obtain ⟨sz, dz, _⟩ := first_copy_regs s
  obtain ⟨sy, _, fy⟩ := second_copy_regs s
  have start : (prepared s).mem = (staged s).mem := rfl
  have y : (staged s).mem = copiedMemory 6 (secondCopy s).mem (source s + 48#64) (frameBase s) := by
    change (copyRun .y (secondCopy s)).mem = _
    rw [(copy_outcome .y (secondCopy s)).2, sy, fy]
    rfl
  have z : (secondCopy s).mem = copiedMemory 6 (firstCopy s).mem
      (source s + 96#64) (destination s + 96#64) := by
    change (copyRun .z (firstCopy s)).mem = _
    rw [(copy_outcome .z (firstCopy s)).2, sz, dz]
    rfl
  rw [start, y, copied_words_memory 6 _ _ _ srcY dstY separateY, z,
    copied_words_memory 6 _ _ _ srcZ dstZ separateZ, first_copy_memory s srcX dstX separateX]
  rfl

#print axioms prepared_memory
end Crypto.BlsG1Neg.RISCV64Actual
