import Proofs.X25519Cswap.RISCV64Code
import Proofs.X25519Cswap.Mask

namespace Crypto.X25519Cswap.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (execute)

def wordAddress (s : CPU) (base : Reg) (offset : Addr) : Addr := s.reg base + offset

def swapMemory (s : CPU) (offset : Addr) (swap : Bool) : Crypto.RISCV64.Memory :=
  let a := wordAddress s 10 offset
  let b := wordAddress s 11 offset
  let x := s.mem.read64 a
  let y := s.mem.read64 b
  (s.mem.write64 a (if swap then y else x)).write64 b (if swap then x else y)

structure WordResult (s : CPU) (offset : Addr) (swap : Bool) (out : CPU) : Prop where
  memory : out.mem = swapMemory s offset swap
  left : out.reg 10 = s.reg 10
  right : out.reg 11 = s.reg 11
  mask : out.reg 12 = s.reg 12
  stack : out.reg 2 = s.reg 2
  link : out.reg 1 = s.reg 1

@[local simp] private theorem advance_reg (s : CPU) (len : Nat) (r : Reg) :
    (s.advance len).reg r = s.reg r := rfl

@[local simp] private theorem write_reg (s : CPU) (m : Crypto.RISCV64.Memory) (r : Reg) :
    (s.write m).reg r = s.reg r := rfl

@[local simp] private theorem advance_mem (s : CPU) (len : Nat) :
    (s.advance len).mem = s.mem := rfl

@[local simp] private theorem put_mem (s : CPU) (r : Reg) (w : Addr) :
    (s.put r w).mem = s.mem := rfl

@[local simp] private theorem write_mem (s : CPU) (m : Crypto.RISCV64.Memory) :
    (s.write m).mem = m := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1100000 in
theorem swapWord_effect (s : CPU) (offset : Addr) (swap : Bool) (mask : s.reg 12 = maskWord swap) :
    WordResult s offset swap (execute (swapWord offset) s) := by
  change s.reg 12#5 = maskWord swap at mask
  constructor <;>
    simp (config := {decide := true}) [execute, swapWord, word, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
      swapMemory, wordAddress]
  rw [mask, masked_left, masked_right]

end Crypto.X25519Cswap.RISCV64
