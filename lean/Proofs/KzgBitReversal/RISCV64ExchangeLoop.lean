import Proofs.KzgBitReversal.RISCV64Exchange
import Proofs.KzgBitReversal.Memory
import Proofs.Poly1305.RISCV64Replay

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (execute_append)

def exchangeCode : Nat → List Op
  | 0 => []
  | n + 1 => exchange ++ exchangeCode n

def exchangeMemory : Nat → Arm64.Memory → Addr → Addr → Arm64.Memory
  | 0, m, _, _ => m
  | n + 1, m, a, b => exchangeMemory n (exchangeWord m a b) (a + 8) (b + 8)

structure Exchanged (s out : CPU) (n : Nat) : Prop where
  memory : out.mem = exchangeMemory n s.mem (s.reg 15#5) (s.reg 16#5)
  pc : out.pc = s.pc + if n = 0 then 0#64 else 26#64
  left : out.reg 15#5 = s.reg 15#5 + BitVec.ofNat 64 (8 * n)
  right : out.reg 16#5 = s.reg 16#5 + BitVec.ofNat 64 (8 * n)
  done : out.reg 28#5 = 0#64

private theorem subtract_count (n : Nat) :
    BitVec.ofNat 64 (8 * (n + 1)) - 8#64 = BitVec.ofNat 64 (8 * n) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem last_exchange (n : Nat) (fits : 8 * (n + 1) < 2 ^ 64) :
    BitVec.ofNat 64 (8 * (n + 1)) = 8#64 ↔ n = 0 := by
  constructor
  · intro equality
    have same := congrArg BitVec.toNat equality
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at same
    omega
  · rintro rfl
    rfl

theorem execute_keeps_register (ops : List Op) (s : CPU) (r : Reg)
    (unchanged : ∀ op ∈ ops, op.target ≠ some r) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change (execute tail (op.step s)).reg r = _
    exact (ih (op.step s) (fun k h => unchanged k (List.mem_cons_of_mem _ h))).trans
      (op.keeps_register s r (unchanged op List.mem_cons_self))

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
theorem exchange_loop (n : Nat) (s : CPU) (fits : 8 * n < 2 ^ 64)
    (remaining : s.reg 28#5 = BitVec.ofNat 64 (8 * n)) :
    Exchanged s (execute (exchangeCode n) s) n := by
  induction n generalizing s with
  | zero =>
    have empty : execute (exchangeCode 0) s = s := by simp [exchangeCode, execute]
    rw [empty]
    exact ⟨rfl, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, remaining⟩
  | succ n ih =>
    let next := execute exchange s
    obtain ⟨mem, left, right, count, pc⟩ := exchange_effect s
    have nextCount : next.reg 28#5 = BitVec.ofNat 64 (8 * n) :=
      count.trans ((congrArg (· - 8#64) remaining).trans (subtract_count n))
    have tail := ih next (by omega) nextCount
    rw [exchangeCode, execute_append]
    refine ⟨?_, ?_, ?_, ?_, tail.done⟩
    · rw [tail.memory, mem, left, right, exchangeMemory]
      rfl
    · rw [tail.pc, pc, remaining]
      by_cases last : n = 0 <;> simp [last_exchange n fits, last]
    · rw [tail.left, left, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
      exact congrArg (_ + ·) (BitVec.add_comm _ _)
    · rw [tail.right, right, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
      exact congrArg (_ + ·) (BitVec.add_comm _ _)

theorem exchange_register_frame (n : Nat) (s : CPU) (r : Reg)
    (kept : r ≠ 15#5 ∧ r ≠ 16#5 ∧ r ≠ 28#5 ∧ r ≠ 29#5 ∧ r ≠ 30#5) :
    (execute (exchangeCode n) s).reg r = s.reg r := by
  apply execute_keeps_register
  intro op present
  have fixed : op ∈ exchange := by
    induction n with
    | zero => simp [exchangeCode] at present
    | succ n ih =>
      exact (List.mem_append.mp present).elim id ih
  have checked : exchange.all (fun op =>
      ([none, some 15#5, some 16#5, some 28#5, some 29#5, some 30#5] : List (Option Reg)).contains
        op.target) = true := by decide +kernel
  have target : op.target ∈ ([none, some 15#5, some 16#5, some 28#5, some 29#5, some 30#5] : List (Option Reg)) :=
    List.contains_iff_mem.mp (List.all_eq_true.mp checked op fixed)
  intro changed
  rw [changed] at target
  simp [kept.1, kept.2.1, kept.2.2.1, kept.2.2.2.1, kept.2.2.2.2] at target

end Crypto.KzgBitReversal.RISCV64
