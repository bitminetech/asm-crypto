import Proofs.BlsFpSqrt.RISCVCompareWord
import Proofs.BlsFpSqrt.Words

namespace Crypto.BlsFpSqrt.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.BlsFpNeg.ARM64 (readWords)

def repetitions : Nat → List Op
  | 0 => []
  | n + 1 => scanStep ++ repetitions n

def accumulate (mem : Arm64.Memory) (left right seed : Addr) : Nat → Addr
  | 0 => seed
  | n + 1 =>
    let off := BitVec.ofNat 64 (8 * n)
    accumulate mem left right seed n ||| (mem.read64 (left + off) ^^^ mem.read64 (right + off))

structure Scanned (s out : CPU) (n : Nat) : Prop where
  pc : out.pc = s.pc + (if n = 0 then 0#64 else 26#64)
  memory : out.mem = s.mem
  stack : out.reg 2#5 = s.reg 2#5
  destination : out.reg 9#5 = s.reg 9#5
  source : out.reg 18#5 = s.reg 18#5
  link : out.reg 1#5 = s.reg 1#5
  left : out.reg 29#5 = s.reg 29#5 + BitVec.ofNat 64 (8 * n)
  right : out.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8 * n)
  count : out.reg 7#5 = 0#64
  difference : out.reg 5#5 = accumulate s.mem (s.reg 29#5) (s.reg 30#5) (s.reg 5#5) n

private theorem visits (n : Nat) (s : CPU) (count : s.reg 7#5 = BitVec.ofNat 64 n) (fits : n < 2 ^ 64) :
    let out := execute (repetitions n) s
    Scanned s out n := by
  induction n generalizing s with
  | zero =>
    exact ⟨by simp [repetitions, execute], rfl, rfl, rfl, rfl, rfl,
      by simp [repetitions, execute], by simp [repetitions, execute], count, rfl⟩
  | succ n ih =>
    rw [repetitions, execute_append]
    let one := execute scanStep s
    have steps := compare_word s
    have nextCount : one.reg 7#5 = BitVec.ofNat 64 n := by
      rw [steps.count, count, BitVec.ofNat_add, BitVec.add_sub_cancel]
    have rest := ih one nextCount (by omega)
    have firstPC : one.pc = if n = 0 then s.pc + 26#64 else s.pc := by
      rw [steps.pc, count]
      have same : BitVec.ofNat 64 (n + 1) = 1#64 ↔ n = 0 := by
        constructor
        · intro equal
          have h := congrArg BitVec.toNat equal
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at h
          change n + 1 = 1 at h
          omega
        · rintro rfl; rfl
      rw [if_congr same rfl rfl]
    refine ⟨?_, rest.memory.trans steps.memory, rest.stack.trans steps.stack,
      rest.destination.trans steps.destination, rest.source.trans steps.source, rest.link.trans steps.link,
      ?_, ?_, rest.count, ?_⟩
    · rw [rest.pc, firstPC]
      by_cases zero : n = 0 <;> simp [zero]
    · rw [rest.left, steps.left, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    · rw [rest.right, steps.right, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    · rw [rest.difference, steps.memory, steps.left, steps.right, steps.difference]
      have init (mem : Arm64.Memory) (left right seed : Addr) (k : Nat) :
          accumulate mem (left + 8#64) (right + 8#64)
            (seed ||| (mem.read64 left ^^^ mem.read64 right)) k = accumulate mem left right seed (k + 1) := by
        induction k with
        | zero => simp [accumulate]
        | succ k ih =>
          simp only [accumulate, ih, BitVec.add_assoc]
          rw [Nat.mul_succ, Nat.add_comm (8 * k), BitVec.ofNat_add]
      exact init _ _ _ _ n

theorem scan_six (s : CPU) (count : s.reg 7#5 = 6#64) :
    Scanned s (execute (repetitions 6) s) 6 :=
  visits 6 s count (by decide)

theorem accumulate_six (m : Arm64.Memory) (left right : Addr) :
    accumulate m left right 0#64 6 = differences (readWords m left) (readWords m right) := by
  simp [accumulate, differences, readWords]

end Crypto.BlsFpSqrt.RISCV64
