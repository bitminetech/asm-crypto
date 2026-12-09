import Proofs.BlsFpNeg.RISCV64StandardCode
import Proofs.BlsFpNeg.Limbs
import Proofs.X25519Add.RISCV64Serial

namespace Crypto.BlsFpNeg.RISCV64.Standard

open Crypto.BlsFpNeg

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Add (Word)
open Crypto.X25519.Add.RISCV64 (scalar flagValue execute_append)
open Crypto.Curve25519Sub (subWord)
open Crypto.Poly1305.RISCV64 (Op execute)

def inputWords (s : CPU) : Words := ⟨s.reg 13, s.reg 14, s.reg 15, s.reg 16, s.reg 17, s.reg 5⟩

def memoryWords (s : CPU) (p : Addr) : Words :=
  ⟨s.mem.read64 p, s.mem.read64 (p + 8), s.mem.read64 (p + 16), s.mem.read64 (p + 24),
    s.mem.read64 (p + 32), s.mem.read64 (p + 40)⟩

private theorem bit_or (a b : Bool) : flagValue a ||| flagValue b = flagValue (a || b) := by
  cases a <;> cases b <;> decide

private theorem compare_bit (a b : Word) :
    (if a.toNat < b.toNat then (1#64) else 0#64) = flagValue (a.ult b) := by
  rw [BitVec.ult_eq_decide]
  by_cases h : a.toNat < b.toNat
  · simp only [h, if_true, decide_true, flagValue, Bool.toNat_true]
  · simp only [h, if_false, decide_false, flagValue, Bool.toNat_false]

private theorem compare_borrow (a b : Word) (borrow : Bool) :
    ((a - b).ult (flagValue borrow) || a.ult b) = (subWord a b borrow).2 := by
  simp only [BitVec.ult_eq_decide, subWord]
  by_cases order : a.toNat < b.toNat
  · have also : a.toNat < b.toNat + borrow.toNat := by omega
    simp [order, also]
  · have h : b ≤ a := Nat.le_of_not_gt order
    have flag : (flagValue borrow).toNat = borrow.toNat := by cases borrow <;> decide
    rw [BitVec.toNat_sub_of_le h, flag]
    simp only [order, decide_false, Bool.or_false]
    have ha : b.toNat ≤ a.toNat := Nat.le_of_not_gt order
    by_cases comparison : a.toNat - b.toNat < borrow.toNat
    · have second : a.toNat < b.toNat + borrow.toNat := by omega
      simp only [comparison, second, decide_true]
    · have second : ¬a.toNat < b.toNat + borrow.toNat := by omega
      simp only [comparison, second, decide_false]


private theorem mask_compare (a : Word) :
    (-(if 0 < a.toNat then 1#64 else 0#64)) = (if a = 0#64 then 0#64 else -1#64) := by
  by_cases zero : a = 0#64
  · simp [zero]
  · have h : a.toNat ≠ 0 := fun n => zero (BitVec.eq_of_toNat_eq n)
    simp [zero, Nat.pos_of_ne_zero h]

def prepare : List Op := loads ++ testZero ++ locate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem prepare_effect (s : CPU) :
    let out := execute prepare s
    let input := memoryWords s (s.reg 11#5)
    inputWords out = input ∧ out.reg 6#5 = nonzeroMask input ∧
      out.reg 11#5 = s.pc + BitVec.ofNat 64 riscvModulusOffset ∧
      out.reg 7#5 = flagValue false ∧ out.reg 10#5 = s.reg 10#5 ∧ out.reg 1#5 = s.reg 1#5 ∧
      out.mem = s.mem ∧ out.pc = s.pc + 56 := by
  simp (config := {decide := true}) [-BitVec.toNat_or, -BitVec.or_eq_zero_iff, prepare, loads, testZero, locate, execute,
    inputWords, memoryWords, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, nonzeroMask, Words.orReduce, BitVec.add_assoc, riscvModulusOffset, Crypto.BlsFpNeg.StandardImage.riscvModulusOffset,
    flagValue]
  exact mask_compare _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem word_effect (s : CPU) (r : Reg) (a : Addr) (borrow : Bool) (known : s.reg 7#5 = flagValue borrow) (stable : r ≠ 28#5) (stableCompare : r ≠ 29#5) (nonzero : r ≠ 0#5) :
    let out := execute (word r a) s
    let v := subWord (s.mem.read64 (s.reg 11#5 + a)) (s.reg r) borrow
    out.mem = s.mem.write64 (s.reg 10#5 + a) (v.1 &&& s.reg 6#5) ∧
      out.reg 7#5 = flagValue v.2 ∧ out.pc = s.pc + 32 := by
  have arithmetic (p x : Word) : p - x - flagValue borrow = (subWord p x borrow).1 := rfl
  simp (config := {decide := true}) [-BitVec.toNat_sub, word, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
    known, stable, stableCompare, nonzero, arithmetic, BitVec.add_assoc, compare_bit, bit_or, compare_borrow]
  rw [Bool.or_comm, compare_borrow]

end Crypto.BlsFpNeg.RISCV64.Standard
