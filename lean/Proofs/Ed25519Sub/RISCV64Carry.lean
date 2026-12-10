import Proofs.Curve25519Sub.FinalArithmetic
import Proofs.Ed25519Sub.RISCV64Program
import Proofs.X25519Add.RISCV64Carry
import Proofs.X25519Add.RISCV64Frames

namespace Crypto.Ed25519.Sub.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Curve25519Sub (subWord)
open Crypto.Curve25519Sub.RISCV64 (sub foldWord)
open Crypto.X25519.Add (Word Words)
open Crypto.X25519.Add.RISCV64 (sumReg flagValue frame scalar)
open Crypto.Poly1305.RISCV64 (Op execute)

private theorem bit_or (a b : Bool) : flagValue a ||| flagValue b = flagValue (a || b) := by
  cases a <;> cases b <;> decide

private theorem compare_bit (a b : Word) :
    (if a.toNat < b.toNat then (1#64) else 0) = flagValue (a.ult b) := by
  rw [BitVec.ult_eq_decide]
  by_cases h : a.toNat < b.toNat
  · simp only [h, if_true, decide_true, flagValue, Bool.toNat_true]
  · simp only [h, if_false, decide_false, flagValue, Bool.toNat_false]
    rfl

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

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9500000 in
theorem difference_word (s : CPU) (i : Fin 4) (off : Addr) (borrow : Bool)
    (inputBorrow : s.reg 29 = flagValue borrow) :
    let di := sumReg i
    let out := execute (differenceWord di off) s
    let value := subWord (s.reg di) (s.mem.read64 (s.reg 11 + off)) borrow
    (out.reg di, out.reg 29) = (value.1, flagValue value.2) := by
  have distinct : ∀ j : Fin 4, sumReg j ≠ 0#5 ∧ sumReg j ≠ 5#5 ∧
      sumReg j ≠ 7#5 ∧ sumReg j ≠ 11#5 ∧ sumReg j ≠ 29#5 := by decide +kernel
  obtain ⟨z, t0, t2, a2, c⟩ := distinct i
  change s.reg 29#5 = flagValue borrow at inputBorrow
  have arithmetic (a b : Word) : a - b - flagValue borrow = (subWord a b borrow).1 := rfl
  simp (config := {decide := true}) [differenceWord, sub, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, z, t0, t2, a2, c,
    Ne.symm t0, Ne.symm t2, Ne.symm a2, Ne.symm c, inputBorrow,
    arithmetic, -BitVec.toNat_sub]
  let a := s.reg (sumReg i)
  let b := s.mem.read64 (s.reg 11#5 + off)
  change ((if (a - b).toNat < (flagValue borrow).toNat then 1#64 else 0) |||
    (if a.toNat < b.toNat then 1#64 else 0)) = flagValue (subWord a b borrow).2
  rw [compare_bit (a - b) (flagValue borrow), compare_bit a b, bit_or, compare_borrow]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9500000 in
theorem first_word (s : CPU) (borrow : Bool) (inputBorrow : s.reg 29 = flagValue borrow) :
    let out := execute first s
    let value := subWord (s.reg 13) (s.mem.read64 (s.reg 11)) borrow
    (out.reg 13, out.reg 29) = (value.1, flagValue value.2) := by
  change s.reg 29#5 = flagValue borrow at inputBorrow
  have arithmetic (a b : Word) : a - b - flagValue borrow = (subWord a b borrow).1 := rfl
  simp (config := {decide := true}) [first, sub, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, inputBorrow,
    arithmetic, -BitVec.toNat_sub]
  let a := s.reg 13#5
  let b := s.mem.read64 (s.reg 11#5)
  change ((if (a - b).toNat < (flagValue borrow).toNat then 1#64 else 0) |||
    (if a.toNat < b.toNat then 1#64 else 0)) = flagValue (subWord a b borrow).2
  rw [compare_bit (a - b) (flagValue borrow), compare_bit a b, bit_or, compare_borrow]

set_option maxRecDepth 8192 in
theorem first_frame (s : CPU) : frame s (execute first s) [13, 10, 7, 29] := by
  refine ⟨?_, ?_⟩
  · simp [first, sub, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  · intro r outside
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    change r ≠ 13#5 ∧ r ≠ 10#5 ∧ r ≠ 7#5 ∧ r ≠ 29#5 at outside
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp [first, sub, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero,
        outside.1, outside.2.1, outside.2.2.1, outside.2.2.2]

set_option maxRecDepth 8192 in
theorem differenceWord_frame (s : CPU) (d : Reg) (off : Addr) :
    frame s (execute (differenceWord d off) s) [d, 5, 7, 29] := by
  refine ⟨?_, ?_⟩
  · simp [differenceWord, sub, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  · intro r outside
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    change r ≠ d ∧ r ≠ 5#5 ∧ r ≠ 7#5 ∧ r ≠ 29#5 at outside
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp [differenceWord, sub, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero,
        outside.1, outside.2.1, outside.2.2.1, outside.2.2.2]

set_option maxRecDepth 8192 in
theorem fold_word (s : CPU) (d source target : Reg)
    (dLive : d ≠ 0#5) (dstLive : target ≠ 0#5)
    (ds : d ≠ target) (st : source ≠ target) (ss : source ≠ 0#5) :
    let out := execute (foldWord d source target) s
    let value := subWord (s.reg d) (s.reg source) false
    (out.reg d, out.reg target) = (value.1, flagValue value.2) := by
  simp [foldWord, sub, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    dLive, dstLive, ds, Ne.symm ds, st, ss, subWord]
  exact compare_bit (s.reg d) (s.reg source)

set_option maxRecDepth 8192 in
theorem foldWord_frame (s : CPU) (d source target : Reg) :
    frame s (execute (foldWord d source target) s) [d, target] := by
  refine ⟨?_, ?_⟩
  · simp [foldWord, sub, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  · intro r outside
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp [foldWord, sub, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero, outside.1, outside.2]

end Crypto.Ed25519.Sub.RISCV64
