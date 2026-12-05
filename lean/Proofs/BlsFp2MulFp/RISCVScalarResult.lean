import Proofs.BlsFp2MulFp.RISCVInvocation
import Proofs.BlsFpMul.RISCVFrame

namespace Crypto.BlsFp2MulFp.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.BlsFpNeg (Words modulus modulusWords ofLE_words)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)

def backingMemory := Crypto.Kzg.FrMul.RISCV64.savedMemory

structure ScalarResult (s t : CPU) where
  result : Words
  memory : t.mem = writeWords (backingMemory s) (s.reg 10) result
  value : result.value = Crypto.BlsFpMul.referenceValue (readLimbs s.mem (s.reg 11)).value (readLimbs s.mem (s.reg 12)).value
  stack : t.reg 2 = s.reg 2
  pc : t.pc = s.reg 1 &&& 18446744073709551614#64

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem multiplication_value {curr out : CPU} {answer : Words}
    (foot : Crypto.BlsFpMul.RISCV64.Footprints curr) (effect : Crypto.BlsFpMul.RISCV64.SerialResult curr out answer) :
    Nonempty (ScalarResult curr out) := by
  have left := Crypto.BlsFpMul.RISCV64.load_limbs_outside curr foot.stack
    (Crypto.BlsFpMul.RISCV64.leftRegion curr) foot.left foot.leftSeparate (by change 48 ≤ 48; decide)
  have right := Crypto.BlsFpMul.RISCV64.load_limbs_outside curr foot.stack
    (Crypto.BlsFpMul.RISCV64.rightRegion curr) foot.right foot.rightSeparate (by change 48 ≤ 48; decide)
  have value := effect.refer.trans (congrArg₂ Crypto.BlsFpMul.referenceValue
    (congrArg Words.value left) (congrArg Words.value right))
  exact ⟨⟨answer, effect.memory, value, effect.stack, effect.pc⟩⟩

end Crypto.BlsFp2MulFp.RISCV64
