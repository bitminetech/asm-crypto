import Proofs.BlsFp2SquareStandard.RISCVInvocation
import Proofs.BlsFpMul.RISCVStandardFrame

namespace Crypto.BlsFp2SquareStandard.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.BlsFpNeg (Words modulus modulusWords ofLE_words)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)

def backingMemory (op : Operation) (s : CPU) : Arm64.Memory :=
  match op with
  | .multiply => Crypto.Kzg.FrMul.RISCV64.savedMemory s
  | .add | .subtract => s.mem

structure ScalarResult (op : Operation) (s t : CPU) where
  result : Words
  memory : t.mem = writeWords (backingMemory op s) (s.reg 12) result
  value : result.value = op.compute (readLimbs s.mem (s.reg 10)).value (readLimbs s.mem (s.reg 11)).value
  status : t.reg 10 = 0
  stack : t.reg 2 = s.reg 2
  pc : t.pc = s.reg 1 &&& 18446744073709551614#64

theorem add_result {start curr : CPU} (placed : Placed start curr)
    (pc : curr.pc = Image.addition.addr start)
    (constant : readLimbs curr.mem (curr.pc + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.riscvModulusOffset) = modulusWords)
    (left : (readLimbs curr.mem (curr.reg 10)).value < modulus)
    (right : (readLimbs curr.mem (curr.reg 11)).value < modulus)
    (allowed : Crypto.BlsFpAdd.RISCV64.Standard.EntryGrants curr) :
    let code := Crypto.BlsFpAdd.RISCV64.Standard.fullCode
    let out := runDecoded code curr
    Path start curr (observations code curr) out ∧
      Nonempty (ScalarResult .add curr out) := by
  obtain ⟨path, memory, ret, stack, status⟩ := execute_add placed pc constant left right allowed
  have value := Crypto.BlsFpAdd.residues_reference _ _ left right
  rw [Crypto.BlsFpAdd.reference, ofLE_words, ofLE_words] at value
  exact ⟨path, ⟨⟨_, memory, value, status, stack, ret⟩⟩⟩

theorem sub_result {start curr : CPU} (placed : Placed start curr)
    (pc : curr.pc = Image.subtract.addr start)
    (constant : readLimbs curr.mem (curr.pc + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset) = modulusWords)
    (left : (readLimbs curr.mem (curr.reg 10)).value < modulus)
    (right : (readLimbs curr.mem (curr.reg 11)).value < modulus)
    (allowed : Crypto.BlsFpSub.RISCV64.Standard.EntryGrants curr) :
    let code := Crypto.BlsFpSub.RISCV64.Standard.fullCode
    let out := runDecoded code curr
    Path start curr (observations code curr) out ∧
      Nonempty (ScalarResult .subtract curr out) := by
  obtain ⟨path, memory, ret, stack, status⟩ := execute_subtract placed pc constant allowed
  have value := Crypto.BlsFpSub.residues_reference _ _ left right
  rw [Crypto.BlsFpSub.reference, ofLE_words, ofLE_words] at value
  exact ⟨path, ⟨⟨_, memory, value, status, stack, ret⟩⟩⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem multiplication_value {curr out : CPU} {answer : Words}
    (foot : Crypto.BlsFpMul.RISCV64.StandardCall.Footprints curr) (effect : Crypto.BlsFpMul.RISCV64.StandardCall.SerialResult curr out answer) :
    Nonempty (ScalarResult .multiply curr out) := by
  have left := Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside curr foot.stack
    (Crypto.BlsFpMul.RISCV64.StandardCall.leftRegion curr) foot.left foot.leftSeparate (by change 48 ≤ 48; decide)
  have right := Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside curr foot.stack
    (Crypto.BlsFpMul.RISCV64.StandardCall.rightRegion curr) foot.right foot.rightSeparate (by change 48 ≤ 48; decide)
  have value := effect.refer.trans (congrArg₂ Crypto.BlsFpMul.referenceValue
    (congrArg Words.value left) (congrArg Words.value right))
  exact ⟨⟨answer, effect.memory, value, effect.status, effect.stack, effect.pc⟩⟩

end Crypto.BlsFp2SquareStandard.RISCV64
