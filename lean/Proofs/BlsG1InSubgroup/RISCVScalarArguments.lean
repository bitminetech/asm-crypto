import Proofs.BlsG1InSubgroup.RISCVWrapperCalls

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvScalarDelta)
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (runDecoded run_core)
open Crypto.Poly1305.RISCV64 (Op scalar execute)

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

def scalarArgOffset (again : Bool) : Addr := if again then 76 else 60

def scalarArguments (again : Bool) : List Crypto.AES128CTR.RISCV64.Op :=
  if again then wrapperSpan 30 4 else wrapperSpan 25 4

def expectedArguments (again : Bool) : List Op :=
  [if again then scalar (.addi 10 2 144) 2 else scalar (.add 10 0 9) 2,
   scalar (.auipc 11 36864) 4,
   scalar (.addi 11 11 (if again then 1890 else 1906)) 4,
   if again then scalar (.add 12 0 2) 2 else scalar (.addi 12 2 144) 2]

theorem scalar_arguments_code (again : Bool) :
    scalarArguments again = (expectedArguments again).map .core := by
  cases again <;> decide +kernel

structure ScalarArguments (again : Bool) (base : Addr) (s out : CPU) : Prop where
  point : out.reg 10 = if again then s.reg 2 + 144#64 else s.reg 9
  scalar : out.reg 11 = base + BitVec.ofInt 64 riscvScalarDelta
  output : out.reg 12 = if again then s.reg 2 else s.reg 2 + 144#64
  stack : out.reg 2 = s.reg 2
  memory : out.mem = s.mem
  pc : out.pc = base + (if again then 88 else 72)

theorem scalar_arguments (again : Bool) (base : Addr) (s : CPU)
    (pc : s.pc = base + scalarArgOffset again) :
    ScalarArguments again base s (runDecoded (scalarArguments again) s) := by
  rw [scalar_arguments_code, run_core]
  cases again <;> constructor <;> simp (config := {decide := true}) [
    expectedArguments, execute, Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg, BitVec.add_assoc, pc, scalarArgOffset, riscvScalarDelta]

#print axioms scalar_arguments

end Crypto.BlsG1InSubgroup.RISCV64
