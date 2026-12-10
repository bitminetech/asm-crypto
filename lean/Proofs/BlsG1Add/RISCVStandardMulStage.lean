import Proofs.BlsG1Add.RISCVStandardLeaf
import Proofs.BlsG1Add.RISCVStandardMontgomery
import Proofs.BlsFpMul.RISCVStandardFrame

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.Kzg.FrMul.RISCV64 (savedMemory stackRegion save_outside)

theorem mul_stage {base : Addr} (c : Invocation base) {output : Fin 15} {a b : Operand} {s : CPU}
    (atLeaf : AtLeaf c.cpu ⟨.mul,output,a,b⟩ s) (placed : Placed c.cpu s)
    (foot : Crypto.BlsFpMul.RISCV64.StandardCall.Footprints s)
    (spill : Crypto.Kzg.FrMul.RISCV64.stackRegion s = (layout c.cpu).spill)
    (inputs : Crypto.BlsFpMul.RISCV64.StandardCall.Inputs s)
    (allowed : Crypto.BlsFpMul.RISCV64.StandardCall.CallGrants s) :
    let code := Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.map Crypto.AES128CTR.RISCV64.Op.core
    let out := runDecoded code s
    Path c.cpu s (observations code s) out ∧ StageEffect (layout c.cpu) ⟨.mul,output,a,b⟩ s.mem out.mem ∧
      out.pc = s.reg 1 &&& 18446744073709551614#64 ∧ out.reg 2 = s.reg 2 ∧ out.reg 10 = 0#64 := by
  obtain ⟨answer, path, result⟩ := execute_montgomery placed atLeaf.pc inputs allowed
  have left := Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside s foot.stack
    (Crypto.BlsFpMul.RISCV64.StandardCall.leftRegion s) foot.left foot.leftSeparate (by change 48 ≤ 48; decide)
  have right := Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside s foot.stack
    (Crypto.BlsFpMul.RISCV64.StandardCall.rightRegion s) foot.right foot.rightSeparate (by change 48 ≤ 48; decide)
  change readLimbs (savedMemory s) (s.reg 10) = readLimbs s.mem (s.reg 10) at left
  change readLimbs (savedMemory s) (s.reg 11) = readLimbs s.mem (s.reg 11) at right
  have value := result.refer.trans (congrArg₂ Crypto.BlsFpMul.referenceValue
    (congrArg Words.value left) (congrArg Words.value right))
  have read_eq (m : Crypto.RISCV64.Memory) (p : Addr) : readLimbs m p = readWords m p := by unfold readWords; rfl
  rw [atLeaf.left, atLeaf.right, read_eq, read_eq] at value
  have frame (p : Addr) (away : ¬(layout c.cpu).spill.Contains p) :
      (savedMemory s).cells p = s.mem.cells p := by
    exact save_outside s foot.stack p (by rwa [spill])
  have effect : StageEffect (layout c.cpu) ⟨.mul,output,a,b⟩ s.mem
      (Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode s).mem := by
    apply leaf_result (s := s) (backing := savedMemory s) (answer := answer) (layout_valid c) atLeaf.destination
    · exact result.memory
    · exact frame
    · exact value
  have runEq : runDecoded (Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.map Crypto.AES128CTR.RISCV64.Op.core) s =
      Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode s :=
    Crypto.AES128CTR.RISCV64.run_core _ _
  dsimp only
  rw [runEq]
  exact ⟨path, effect, result.pc, result.stack, result.status⟩

end Crypto.BlsG1Add.Standard.RISCV64
