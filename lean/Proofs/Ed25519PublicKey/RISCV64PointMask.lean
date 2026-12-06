import Proofs.Ed25519PublicKey.RISCV64NativeCode
import Proofs.SHA512Block.RISCV64FirstRoundCode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.SHA512Block.RISCV64 (scalar)

private def op (scalarOp : Crypto.RISCV64.Op) (width : Nat) : NativeOp :=
  .core (.core (.core (scalar scalarOp width)))

def pointMask : List NativeOp :=
  [op (.srli 5 18 3#6) 4, op (.add 5 5 9) 2, op (.load .byte 5 5 0) 4,
    op (.andi 6 18 7#64) 4, .core (.shiftRight 5 5 6), op (.andi 5 5 1#64) 4,
    .core (.core (.core (.core (.core (.sub 6 0 5))))),
    op (.add 7 0 2) 2, op (.addi 28 2 128#64) 4]

def pointMaskImage := (Ed25519PublicKeyImage.RISCV64.point_mul.drop 76).take 9

theorem pointMask_decodes : pointMaskImage.mapM decodeNative = some pointMask := by decide +kernel

def maskRun (s : CPU) := pointMask.foldl (fun before instr => instr.step before) s

def maskBits (s : CPU) : Addr :=
  let i := s.reg 18#5
  let word := (s.mem.read8 ((i >>> 3) + s.reg 9#5)).zeroExtend 64
  word >>> ((i &&& 7#64).toNat % 64)

def scalarBit (s : CPU) : Bool := (maskBits s).getLsbD 0

private theorem fromMaskBit (x : Addr) :
    0#64 - (x &&& 1#64) = if x.getLsbD 0 then -1#64 else 0#64 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.getLsbD 0 <;> decide +kernel

structure PointMaskResult (s out : CPU) : Prop where
  mask : out.reg 6#5 = if scalarBit s then -1#64 else 0#64
  start : out.reg 7#5 = s.reg 2#5
  limit : out.reg 28#5 = s.reg 2#5 + 128#64
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 32#64
  stack : out.reg 2#5 = s.reg 2#5
  scalar : out.reg 9#5 = s.reg 9#5
  index : out.reg 18#5 = s.reg 18#5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem pointMask_effect (s : CPU) : PointMaskResult s (maskRun s) := by
  constructor <;>
    simp (config := {decide := true}) [maskRun, pointMask, scalarBit, maskBits, op, NativeOp.step,
      Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Width.load,
      CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]
  simpa [maskBits, CPU.reg] using fromMaskBit (maskBits s)

end Crypto.Ed25519.PublicKey.RISCV64
