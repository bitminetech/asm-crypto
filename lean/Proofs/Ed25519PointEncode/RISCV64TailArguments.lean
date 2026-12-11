import Proofs.Ed25519PointEncode.RISCV64PowerReplay

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort

inductive FieldStage where
  | multiplyX
  | multiplyY
  | freezeX
  | freezeY

def FieldStage.code : FieldStage → List Op
  | .multiplyX => encodeXCall
  | .multiplyY => encodeYCall
  | .freezeX => encodeFreezeXCall
  | .freezeY => encodeFreezeYCall

def FieldStage.offset : FieldStage → Nat
  | .multiplyX => 50
  | .multiplyY => 60
  | .freezeX => 72
  | .freezeY => 80

def FieldStage.resume : FieldStage → Nat
  | .multiplyX => 60
  | .multiplyY => 72
  | .freezeX => 80
  | .freezeY => 88

def FieldStage.target : FieldStage → Nat
  | .multiplyX | .multiplyY => multiplyOffset
  | .freezeX | .freezeY => freezeOffset

def FieldStage.left (s : CPU) : FieldStage → Addr
  | .multiplyX => s.reg 9#5
  | .multiplyY => s.reg 9#5 + 32#64
  | .freezeX => s.reg 2#5 + 32#64
  | .freezeY => s.reg 2#5 + 64#64

def FieldStage.right (s : CPU) : FieldStage → Addr
  | .freezeY => s.reg 2#5 + 32#64
  | _ => s.reg 2#5

structure FieldArguments (stage : FieldStage) (s out : CPU) : Prop where
  left : out.reg 10#5 = stage.left s
  right : out.reg 11#5 = stage.right s
  destinationX : stage = .multiplyX → out.reg 12#5 = s.reg 2#5 + 32#64
  destinationY : stage = .multiplyY → out.reg 12#5 = s.reg 2#5 + 64#64
  stack : out.reg 2#5 = s.reg 2#5
  point : out.reg 9#5 = s.reg 9#5
  output : out.reg 8#5 = s.reg 8#5
  pc : out.pc = s.pc + BitVec.ofNat 64 (stage.target - stage.offset)
  link : out.reg 1#5 = s.pc + BitVec.ofNat 64 (stage.resume - stage.offset)
  memory : out.mem = s.mem

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
theorem FieldStage.argumentEffect (stage : FieldStage) (s : CPU) :
    FieldArguments stage s (execute stage.code s) := by
  cases stage <;> constructor <;>
    simp (config := {decide := true}) [FieldStage.code, FieldStage.left, FieldStage.right, FieldStage.target,
      FieldStage.offset, FieldStage.resume, encodeXCall, encodeYCall, encodeFreezeXCall, encodeFreezeYCall,
      multiplyOffset, freezeOffset, execute, Crypto.Poly1305.RISCV64.scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.reg, CPU.advance, CPU.put, BitVec.add_assoc]

end Crypto.Ed25519.PointEncode.RISCV64
