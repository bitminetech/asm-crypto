import Proofs.Ed25519ScalarReduce.RISCVCode

namespace Crypto.Ed25519.ScalarReduce.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64

structure ArgumentView (s out : CPU) (a b c d : Addr) : Prop where
  first : out.reg 10#5 = a
  second : out.reg 11#5 = b
  third : out.reg 12#5 = c
  fourth : out.reg 13#5 = d
  resultPointer : out.reg 8#5 = s.reg 8#5
  modulusPointer : out.reg 9#5 = s.reg 9#5
  stack : out.reg 2#5 = s.reg 2#5
  memory : out.mem = s.mem

theorem mulLower_arguments (s : CPU) :
    ArgumentView s (execute mulLowerArgs s) (s.reg 2#5) (s.reg 9#5 + 72)
      (s.reg 9#5) (s.reg 2#5 + 64) := by
  constructor <;> simp (config := {decide := true}) [mulLowerArgs, move, addr, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.reg, CPU.put, CPU.advance]

theorem mulUpper_arguments (s : CPU) :
    ArgumentView s (execute mulUpperArgs s) (s.reg 2#5 + 32) (s.reg 9#5 + 104)
      (s.reg 9#5) (s.reg 2#5 + 96) := by
  constructor <;> simp (config := {decide := true}) [mulUpperArgs, move, addr, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.reg, CPU.put, CPU.advance]

theorem add_arguments (s : CPU) :
    ArgumentView s (execute addArgs s) (s.reg 2#5) (s.reg 2#5 + 64) (s.reg 2#5 + 96) (s.reg 9#5) := by
  constructor <;> simp (config := {decide := true}) [addArgs, move, addr, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.reg, CPU.put, CPU.advance]

end Crypto.Ed25519.ScalarReduce.RISCV64
