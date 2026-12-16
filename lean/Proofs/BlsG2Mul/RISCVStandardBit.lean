import Proofs.BlsG2Mul.RISCVStandardBlocks
import Proofs.P256PointMul.RISCVControl

namespace Crypto.BlsG2Mul.Standard.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

def inspect : List Op := span 41 5
def mask : List Op := span 46 2

set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

theorem inspect_exact : inspect = Crypto.P256.PointMul.RISCV64.inspect := by decide +kernel

theorem inspect_effect (s : CPU) (i : Fin 256)
    (index : s.reg 19#5 = BitVec.ofNat 64 i.val) :
    ((execute inspect s).reg 5#5).getLsbD 0 =
      (readLimbs s.mem (s.reg 18#5)).value.testBit i.val := by
  rw [inspect_exact]
  exact (Crypto.P256.PointMul.RISCV64.inspect_effect s i index).bit

theorem mask_exact : mask =
    [scalar (.andi 5 5 1) 4, .core (.core (.core (.core (.sub 5 0 5))))] := by decide +kernel

private theorem mask_bit (x : BitVec 64) :
    0#64 - (x &&& 1#64) = if x.getLsbD 0 then -1#64 else 0#64 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.getLsbD 0 <;> decide +kernel

theorem mask_effect (s : CPU) :
    (execute mask s).reg 5#5 = if (s.reg 5#5).getLsbD 0 then -1#64 else 0#64 := by
  simp (config := {decide := true}) [mask_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg]
  exact mask_bit _

#print axioms inspect_effect
#print axioms mask_effect
end Crypto.BlsG2Mul.Standard.RISCV64
