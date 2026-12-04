import Proofs.AES128GHASH.RISCV64.Inner

open AES128GHASH.Image

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def latch : List Op :=
  [scalar (.addi 8 8 (-1#64)) 2, scalar (.branch .ne 8 0 (-66#64)) 2]

theorem latch_decodes :
    ((riscv64.filter fun (off, _) => 0x248 ≤ off && off < 0x24c).map Prod.snd).mapM
      decodeChunk = some latch := by decide +kernel

def body (s : CPU) := runDecoded tail (execMask s)
def rounds (s : CPU) := s.reg 8#5
def hasReduction (s : CPU) : Prop := s.reg 9#5 = 0xe100000000000000#64

private theorem explicit_tail :
    tail = [scalar (.slli 14 14 1) 2, scalar (.srli 5 15 63) 4,
      scalar (.or 14 14 5) 4, scalar (.slli 15 15 1) 2, scalar (.and 5 28 30) 4,
      scalar (.xor 6 6 5) 4, scalar (.and 5 29 30) 4, scalar (.xor 7 7 5) 4,
      scalar (.andi 30 29 1) 4, .core (.core (.core (.sub 30 0 30))),
      scalar (.slli 5 28 63) 4, scalar (.srli 29 29 1) 4, scalar (.or 29 29 5) 4,
      scalar (.srli 28 28 1) 4, scalar (.and 5 9 30) 4, scalar (.xor 28 28 5) 4] := rfl

private theorem body_control (s : CPU) :
    rounds (body s) = rounds s ∧ (body s).reg 9#5 = s.reg 9#5 := by
  simp (config := {decide := true}) [body, rounds, runDecoded, explicit_tail, scalar, execMask, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step]

theorem latch_effect (s : CPU) :
    let out := runDecoded latch s
    rounds out = rounds s - 1#64 ∧ limbsState out = limbsState s ∧
    out.mem = s.mem ∧ out.reg 9#5 = s.reg 9#5 ∧
    out.pc = (if rounds s = 1#64 then s.pc + 4#64 else s.pc - 64#64) := by
  have subtract : s.reg 8#5 + (-1#64) = s.reg 8#5 - 1#64 := (BitVec.sub_eq_add_neg _ _).symm
  have zero : s.reg 8#5 - 1#64 = 0#64 ↔ s.reg 8#5 = 1#64 := by
    constructor
    · intro e
      simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using congrArg (· + 1#64) e
    · intro e
      rw [e, BitVec.sub_self]
  have addsZero : s.reg 8#5 + 18446744073709551615#64 = 0#64 ↔ s.reg 8#5 = 1#64 :=
    by
      change s.reg 8#5 + (-1#64) = 0#64 ↔ s.reg 8#5 = 1#64
      rw [subtract]
      exact zero
  by_cases last : s.reg 8#5 = 1#64 <;>
    simp (config := {decide := true}) [latch, scalar, runDecoded, Op.step, rounds, limbsState,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken,
    BitVec.add_assoc, BitVec.sub_eq_add_neg, addsZero, last] <;>
    simp (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance]

def cycle (s : CPU) := runDecoded latch (body s)

theorem cycle_effect (s : CPU) (constant : hasReduction s) :
    let out := cycle s
    rounds out = rounds s - 1#64 ∧ limbsState out = step (limbsState s) ∧
    out.mem = s.mem ∧ hasReduction out ∧
    out.pc = (if rounds s = 1#64 then s.pc + 68#64 else s.pc) := by
  obtain ⟨bits, mem, pc⟩ := body_effect s constant
  obtain ⟨counter, key⟩ := body_control s
  obtain ⟨left, stay, sameMem, sameKey, next⟩ := latch_effect (body s)
  refine ⟨left.trans (congrArg (· - 1#64) counter), stay.trans bits, sameMem.trans mem,
    sameKey.trans (key.trans constant), ?_⟩
  change (runDecoded latch (body s)).pc = _
  rw [next, counter, show (body s).pc = _ from pc]
  by_cases final : rounds s = 1#64 <;> simp [final, BitVec.add_assoc, BitVec.add_sub_cancel]

#print axioms cycle_effect
end AES128GHASH.RV64
