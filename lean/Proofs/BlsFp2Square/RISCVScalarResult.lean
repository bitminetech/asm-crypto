import Proofs.BlsFp2Square.RISCVInvocation
import Proofs.BlsFpMul.RISCVFrame

namespace Crypto.BlsFp2Square.RISCV64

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
  memory : t.mem = writeWords (backingMemory op s) (s.reg 10) result
  value : result.value = op.compute (readLimbs s.mem (s.reg 11)).value (readLimbs s.mem (s.reg 12)).value
  stack : t.reg 2 = s.reg 2
  pc : t.pc = s.reg 1 &&& 18446744073709551614#64

theorem add_result {start curr : CPU} (placed : Placed start curr)
    (pc : curr.pc = Image.addition.addr start)
    (constant : readLimbs curr.mem (Crypto.BlsFpAdd.RISCV64.constantAddr curr.pc) = modulusWords)
    (left : (readLimbs curr.mem (curr.reg 11)).value < modulus)
    (right : (readLimbs curr.mem (curr.reg 12)).value < modulus)
    (allowed : Crypto.BlsFpAdd.RISCV64.CallGrants curr) :
    let code := Crypto.BlsFpAdd.RISCV64.code
    let out := runDecoded code curr
    Path start curr (observations code curr) out ∧
      Nonempty (ScalarResult .add curr out) := by
  obtain ⟨path, memory, ret, stack⟩ := execute_add placed pc constant left right allowed
  have value := Crypto.BlsFpAdd.residues_reference _ _ left right
  rw [Crypto.BlsFpAdd.reference, ofLE_words, ofLE_words] at value
  exact ⟨path, ⟨⟨_, memory, value, stack, ret⟩⟩⟩

theorem sub_result {start curr : CPU} (placed : Placed start curr)
    (pc : curr.pc = Image.subtract.addr start)
    (constant : readLimbs curr.mem (Crypto.BlsFpSub.RISCV64.constantAddr curr.pc) = modulusWords)
    (left : (readLimbs curr.mem (curr.reg 11)).value < modulus)
    (right : (readLimbs curr.mem (curr.reg 12)).value < modulus)
    (allowed : Crypto.BlsFpSub.RISCV64.CallGrants curr) :
    let code := Crypto.BlsFpSub.RISCV64.code
    let out := runDecoded code curr
    Path start curr (observations code curr) out ∧
      Nonempty (ScalarResult .subtract curr out) := by
  obtain ⟨path, memory, ret, stack⟩ := execute_subtract placed pc constant allowed
  have value := Crypto.BlsFpSub.residues_reference _ _ left right
  rw [Crypto.BlsFpSub.reference, ofLE_words, ofLE_words] at value
  exact ⟨path, ⟨⟨_, memory, value, stack, ret⟩⟩⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem multiplication_value {curr out : CPU} {answer : Words}
    (foot : Crypto.BlsFpMul.RISCV64.Footprints curr) (effect : Crypto.BlsFpMul.RISCV64.SerialResult curr out answer) :
    Nonempty (ScalarResult .multiply curr out) := by
  have left := Crypto.BlsFpMul.RISCV64.load_limbs_outside curr foot.stack
    (Crypto.BlsFpMul.RISCV64.leftRegion curr) foot.left foot.leftSeparate (by change 48 ≤ 48; decide)
  have right := Crypto.BlsFpMul.RISCV64.load_limbs_outside curr foot.stack
    (Crypto.BlsFpMul.RISCV64.rightRegion curr) foot.right foot.rightSeparate (by change 48 ≤ 48; decide)
  have value := effect.refer.trans (congrArg₂ Crypto.BlsFpMul.referenceValue
    (congrArg Words.value left) (congrArg Words.value right))
  exact ⟨⟨answer, effect.memory, value, effect.stack, effect.pc⟩⟩

end Crypto.BlsFp2Square.RISCV64
