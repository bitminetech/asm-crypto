import Proofs.BlsG1Neg.ARM64ActualPreserve

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Neg.ARM64 (Word coordinate coordinate_valid coordinate_inside words_from_cells pointAt)
open Crypto.BlsFpNeg.ARM64.Standard.Actual (Operands readWords constantAddr)

set_option maxRecDepth 8192 in
theorem Invocation.childOperands {base : Word} (c : Invocation base) :
    Operands (runDecoded Crypto.BlsFpNeg.ARM64.Standard.entryMoves (called c.cpu)) := by
  have branch := call_outcome base c.cpu c.pc c.prefixGrants
  have prep := prefix_effect c.cpu c.prefixGrants
  obtain ⟨dst, src, _, mem, _, _, pc⟩ := Crypto.BlsFpNeg.ARM64.Standard.prefix_effect (called c.cpu)
  have table : constantAddr (runDecoded Crypto.BlsFpNeg.ARM64.Standard.entryMoves (called c.cpu)) = (modulusRegion base).base := by
    unfold constantAddr modulusRegion Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion
    rw [pc, branch.pc]
    simp [Crypto.BlsFpNeg.ARM64.Standard.arm64ModulusOffset, Crypto.BlsFpNeg.StandardImage.arm64ModulusOffset, BitVec.add_assoc]
  have memory : (called c.cpu).mem = (prepared c.cpu).mem := branch.memory.trans prep.memory.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [mem, src, branch.source, memory, Nat.mul_comm]
    apply c.readable
    apply caller_region_read _ _ c.stageValid (fun p h => c.readFrame p (c.stageInside p h))
    have := i.isLt
    change 8 * i.val + 8 ≤ 48
    omega
  · intro i
    rw [mem, table, memory]
    apply c.readable
    apply caller_region_read _ _ c.modulusValid c.readModulus
    have := i.isLt
    change i.val * 8 + 8 ≤ 48
    omega
  · rw [mem, table, memory, ← c.modulus]
    apply words_from_cells c.modulusValid
    intro address inside
    exact c.prefixFrame address (fun h => c.frameModulus address ⟨h, inside⟩)
      (fun h => c.outputModulus address ⟨h, inside⟩)
  · intro i
    rw [mem, dst, branch.destination, memory, Nat.mul_comm]
    apply c.writable
    have rights := (c.coordGrants 1 i.val i.isLt).2
    simpa [coordinate] using rights

theorem Invocation.canonicalY {base : Word} (c : Invocation base) :
    (readWords c.cpu.mem (c.cpu.readReg64 .x0 + 48#64)).value < Crypto.BlsFpNeg.modulus := by
  have h := c.inputPoint.2.1
  simpa [Crypto.BlsG1Neg.Valid, Crypto.BlsFpNeg.Valid, pointAt, coordinate, readWords,
    Crypto.BlsFpNeg.ARM64.readWords, Crypto.BlsFpNeg.ofLE_words] using h

set_option maxRecDepth 8192 in
theorem Invocation.childSerial {base : Word} (c : Invocation base) :
    let input := readWords c.cpu.mem (c.cpu.readReg64 .x0 + 48#64)
    let out := afterFp c.cpu
    out.mem = Crypto.BlsFpNeg.ARM64.Standard.Actual.writeWords (staged c.cpu).mem
      (c.cpu.readReg64 .x1 + 48#64) (Crypto.BlsFpNeg.negateWords input) ∧
      out.pc = base + 148#64 ∧ out.sp = c.cpu.sp - 144#64 ∧ out.status = .Running ∧
      out.readReg64 .x0 = 0#64 ∧ (Crypto.BlsFpNeg.negateWords input).value = Crypto.BlsFpNeg.ethlibReference input.bytes := by
  have h := child_original base c.cpu c.pc c.prefixGrants c.apart c.childOperands c.canonicalY
  simpa only [c.live] using h

#print axioms Invocation.childSerial
#print axioms Invocation.childOperands
end Crypto.BlsG1Neg.ARM64Actual
