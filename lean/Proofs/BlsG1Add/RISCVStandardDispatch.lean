import Proofs.BlsG1Add.RISCVStandardAddSubStage
import Proofs.BlsG1Add.RISCVStandardMulResources
import Proofs.AES128CTR.RISCV64RegisterFrame

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpNeg (modulusWords modulus Words)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.AES128CTR.RISCV64 (runDecoded observations run_keeps_register)

structure Pools (start s : CPU) : Prop where
  words : ∀ op, readLimbs s.mem (poolRegion start op).base = modulusWords
  inverse : s.mem.read64 ((poolRegion start .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem child_pipeline {base : Addr} (c : Invocation base) {stage : Stage} {s : CPU}
    (atLeaf : AtLeaf c.cpu stage s) (placed : Placed c.cpu s)
    (windows : Windows (layout c.cpu) (poolRegion c.cpu stage.operation) s.mem)
    (pool : Pools c.cpu s)
    (separatedLeft : stage.left ≠ .temporary stage.output)
    (separatedRight : stage.right ≠ .temporary stage.output)
    (canA : operandValue (layout c.cpu) s.mem stage.left < modulus)
    (canB : operandValue (layout c.cpu) s.mem stage.right < modulus) :
    let out := runDecoded (leafCode stage.operation) s
    Path c.cpu s (observations (leafCode stage.operation) s) out ∧
      StageEffect (layout c.cpu) stage s.mem out.mem ∧
      out.reg 9 = s.reg 9 ∧ out.reg 18 = s.reg 18 ∧ out.reg 19 = s.reg 19 ∧ out.reg 2 = s.reg 2 ∧
      out.pc = s.reg 1 &&& 18446744073709551614#64 ∧ out.reg 10 = 0#64 := by
  rcases stage with ⟨op, output, a, b⟩
  cases op with
  | add =>
    have table : s.pc + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.riscvModulusOffset = (poolRegion c.cpu .add).base := by
      rw [atLeaf.pc]
      simp only [imageFor, Image.addr, Crypto.BlsG1Add.StandardImage.riscvAddDelta, poolRegion,
        Crypto.BlsFpAdd.StandardImage.riscvModulusOffset]
      bv_omega
    have constant : readLimbs s.mem (s.pc + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.riscvModulusOffset) = modulusWords := by
      rw [table]; exact pool.words .add
    obtain ⟨path, effect, ret, stack, zero⟩ := add_stage c atLeaf placed constant canA canB (add_grants c atLeaf windows)
    have reg9 : (runDecoded Crypto.BlsFpAdd.RISCV64.Standard.fullCode s).reg 9 = s.reg 9 := by
      apply run_keeps_register; decide +kernel
    have reg18 : (runDecoded Crypto.BlsFpAdd.RISCV64.Standard.fullCode s).reg 18 = s.reg 18 := by
      apply run_keeps_register; decide +kernel
    have reg19 : (runDecoded Crypto.BlsFpAdd.RISCV64.Standard.fullCode s).reg 19 = s.reg 19 := by
      apply run_keeps_register; decide +kernel
    exact ⟨path,effect,reg9,reg18,reg19,stack,ret,zero⟩
  | sub =>
    have table : s.pc + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset = (poolRegion c.cpu .sub).base := by
      rw [atLeaf.pc]
      simp only [imageFor, Image.addr, Crypto.BlsG1Add.StandardImage.riscvSubDelta, poolRegion,
        Crypto.BlsFpSub.StandardImage.riscvModulusOffset]
      bv_omega
    have constant : readLimbs s.mem (s.pc + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset) = modulusWords := by
      rw [table]; exact pool.words .sub
    obtain ⟨path, effect, ret, stack, zero⟩ := sub_stage c atLeaf placed constant canA canB (sub_grants c atLeaf windows)
    have reg9 : (runDecoded Crypto.BlsFpSub.RISCV64.Standard.fullCode s).reg 9 = s.reg 9 := by
      apply run_keeps_register; decide +kernel
    have reg18 : (runDecoded Crypto.BlsFpSub.RISCV64.Standard.fullCode s).reg 18 = s.reg 18 := by
      apply run_keeps_register; decide +kernel
    have reg19 : (runDecoded Crypto.BlsFpSub.RISCV64.Standard.fullCode s).reg 19 = s.reg 19 := by
      apply run_keeps_register; decide +kernel
    exact ⟨path,effect,reg9,reg18,reg19,stack,ret,zero⟩
  | mul =>
    obtain ⟨foot, spill, table⟩ := mul_footprints c atLeaf separatedLeft separatedRight
    have allowed := mul_grants c atLeaf spill table windows
    have inputs := mul_inputs c atLeaf foot table (pool.words .mul) pool.inverse canB
    obtain ⟨path, effect, ret, stack, zero⟩ := mul_stage c atLeaf placed foot spill inputs allowed
    obtain ⟨answer, childPath, result⟩ := execute_montgomery placed atLeaf.pc inputs allowed
    have reg9 := Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved s _ answer foot result (9,1) (by decide)
    have reg18 := Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved s _ answer foot result (18,2) (by decide)
    have reg19 := Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved s _ answer foot result (19,3) (by decide)
    have runEq : runDecoded (leafCode .mul) s = Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode s :=
      Crypto.AES128CTR.RISCV64.run_core _ _
    rw [← runEq] at reg9 reg18 reg19
    exact ⟨path,effect,reg9,reg18,reg19,stack,ret,zero⟩

end Crypto.BlsG1Add.Standard.RISCV64
