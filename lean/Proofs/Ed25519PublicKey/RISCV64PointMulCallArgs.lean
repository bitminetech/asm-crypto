import Proofs.Ed25519PublicKey.RISCV64PointMulControlSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64

structure PointDoubleArgs (s out : CPU) : Prop where
  stack : out.reg 2#5 = s.reg 2#5
  target : out.reg 10#5 = s.reg 2#5
  input : out.reg 11#5 = s.reg 2#5
  link : out.reg 1#5 = s.pc + 8#64
  pc : out.pc = s.pc + 724#64
  memory : out.mem = s.mem

structure PointAddArgs (s out : CPU) : Prop where
  stack : out.reg 2#5 = s.reg 2#5
  target : out.reg 10#5 = s.reg 2#5 + 128#64
  left : out.reg 11#5 = s.reg 2#5
  right : out.reg 12#5 = s.reg 2#5 + 256#64
  link : out.reg 1#5 = s.pc + 10#64
  pc : out.pc = s.pc + 204#64
  memory : out.mem = s.mem

set_option maxRecDepth 8192 in
theorem doubleEntry_args (s : CPU) : PointDoubleArgs s (doubleEntry s) := by
  constructor <;>
    simp (config := {decide := true}) [doubleEntry, pointDoubleCall, execute, Op.step,
      Crypto.SHA512Block.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem addEntry_args (s : CPU) : PointAddArgs s (addEntry s) := by
  constructor <;>
    simp (config := {decide := true}) [addEntry, pointAddCall, execute, Op.step,
      Crypto.SHA512Block.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

end Crypto.Ed25519.PublicKey.RISCV64
