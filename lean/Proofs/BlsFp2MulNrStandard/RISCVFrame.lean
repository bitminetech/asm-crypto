import Proofs.BlsFp2MulNrStandard.RISCVCode
import Proofs.BlsFpSub.RISCVStandardEntryPath

namespace Crypto.BlsFp2MulNrStandard.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (writeWords)

def frameBase (s : CPU) : Word := s.reg 2#5 - 32#64
def frameWord (s : CPU) (i : Nat) : Word :=
  if i = 0 then s.reg 1#5 else if i = 1 then s.reg 9#5 else if i = 2 then s.reg 18#5 else s.reg 19#5

def entered (s : CPU) : CPU :=
  let save := (s.put 2#5 (frameBase s)).write (writeWords s.mem (frameBase s) (frameWord s) 4)
  let one := save.put 9#5 (s.reg 10#5)
  let two := one.put 19#5 (s.reg 11#5)
  let three := two.put 18#5 (s.reg 10#5 + 48#64)
  let four := three.put 11#5 (s.reg 10#5 + 48#64)
  (four.put 12#5 (s.reg 11#5)).advance 22

def returned (s : CPU) : CPU :=
  let stack := s.reg 2#5
  let r := fun off : Word => s.mem.read64 (stack + off)
  let one := s.put 19#5 (r 24)
  let two := one.put 18#5 (r 16)
  let three := two.put 9#5 (r 8)
  let four := three.put 1#5 (r 0)
  { four.put 2#5 (stack + 32#64) with pc := r 0 &&& ~~~1#64 }

theorem enter_effect (s : CPU) : runDecoded enter s = entered s := by
  simp (config := {decide := true}) [runDecoded, enter, entered, keepPointers,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg, writeWords, frameWord, frameBase,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem leave_effect (s : CPU) : runDecoded leave s = returned s := by
  simp (config := {decide := true}) [runDecoded, leave, returned,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg, BitVec.add_assoc]

end Crypto.BlsFp2MulNrStandard.RISCV64
