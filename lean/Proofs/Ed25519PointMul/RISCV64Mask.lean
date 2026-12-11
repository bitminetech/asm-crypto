import Proofs.Ed25519PointMul.RISCV64Code
import Proofs.SHA512Block.RISCV64FirstRoundCode

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64 (scalar)

open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp)

def maskRun (s : CPU) := maskCode.foldl (fun before instr => instr.step before) s

def maskBits (s : CPU) : Addr :=
  let i := s.reg 18#5
  let word := (s.mem.read8 ((i >>> 3) + s.reg 9#5)).zeroExtend 64
  word >>> ((i &&& 7#64).toNat % 64)

def scalarBit (s : CPU) : Bool := (maskBits s).getLsbD 0

private theorem fromMaskBit (x : Addr) :
    (x &&& 1#64) + (-1#64) = if x.getLsbD 0 then 0#64 else -1#64 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.getLsbD 0 <;> decide +kernel

structure PointMaskResult (s out : CPU) : Prop where
  mask : out.reg 5#5 = if scalarBit s then 0#64 else -1#64
  start : out.reg 7#5 = s.reg 2#5
  limit : out.reg 13#5 = s.reg 2#5 + 128#64
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 28#64
  stack : out.reg 2#5 = s.reg 2#5
  scalar : out.reg 9#5 = s.reg 9#5
  index : out.reg 18#5 = s.reg 18#5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem pointMask_effect (s : CPU) : PointMaskResult s (maskRun s) := by
  constructor <;>
    simp (config := {decide := true}) [maskRun, maskCode, scalarBit, maskBits, NativeOp.step,
      Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Width.load,
      CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]
  simpa [maskBits, CPU.reg] using fromMaskBit (maskBits s)

end Crypto.Ed25519.PointMul.RISCV64
