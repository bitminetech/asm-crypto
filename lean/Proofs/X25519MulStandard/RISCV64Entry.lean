import Proofs.X25519MulStandard.RISCV64StackProduct

namespace Crypto.X25519.Mul.Standard.RISCV64


open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.RISCV64 (memoryWords scalar)

def inputA (s : CPU) : Words := memoryWords s (s.reg 10)

def inputB (s : CPU) : Words := memoryWords s (s.reg 11)

def stackBase (s : CPU) : Addr := s.reg 2 - 64

structure EntryResult (s t : CPU) : Prop where
  left : leftWords t = inputA s
  right : rightWords t = inputB s
  accumulator : (readAccumulator t).value = 0
  stack : t.reg 2 = stackBase s
  memory : t.mem = s.mem
  target : t.reg 12 = s.reg 12
  ret : t.reg 1 = s.reg 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem entry_effect (s : CPU) : EntryResult s (execute entry s) := by
  have zs : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  have sub : (-64 : Addr) = 18446744073709551552#64 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [entry, inputA, inputB, memoryWords, leftWords, rightWords, stackBase,
      clear, execute, readAccumulator, Accumulator.value, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
      zs, BitVec.sub_eq_add_neg, sub]

end Crypto.X25519.Mul.Standard.RISCV64
