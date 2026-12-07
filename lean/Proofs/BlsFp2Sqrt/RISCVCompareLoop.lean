import Proofs.BlsFp2Sqrt.RISCVCompare

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFp2Sqrt.ARM64 (diffFold read_differences)
open Crypto.BlsFpSqrt (differences_zero)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

def compareMany : Nat → CPU → CPU
  | 0, s => s
  | n+1, s => compareMany n (compareIteration s)

structure CompareResult (s t : CPU) (n : Nat) : Prop where
  memory : t.mem = s.mem
  counter : t.reg 13#5 = 0#64
  combined : t.reg 15#5 = diffFold s.mem n (s.reg 11#5) (s.reg 12#5) (s.reg 15#5)
  finish : t.pc = if n = 0 then s.pc else s.pc + 16#64

theorem compare_many (n : Nat) (s : CPU) (count : s.reg 13#5 = BitVec.ofNat 64 n) (small : n ≤ 6) :
    CompareResult s (compareMany n s) n := by
  induction n generalizing s with
  | zero =>
    change CompareResult s s 0
    exact ⟨rfl, count, rfl, rfl⟩
  | succ n ih =>
    let next := compareIteration s
    have step : CompareIteration s next n := compare_iteration n count (by omega)
    have rest := ih next step.counter (by omega)
    refine ⟨rest.memory.trans step.memory, rest.counter, ?_, ?_⟩
    · exact rest.combined.trans (by rw [step.memory, step.lhs, step.rhs, step.difference]; rfl)
    · exact rest.finish.trans (by
        rw [step.pc, if_neg (Nat.succ_ne_zero n)]
        cases n <;> rfl)

theorem comparison_zero (s : CPU) (counter : s.reg 13#5 = 6#64) (initial : s.reg 15#5 = 0#64) :
    (compareMany 6 s).reg 15#5 = 0#64 ↔
      (readLimbs s.mem (s.reg 11#5)).value = (readLimbs s.mem (s.reg 12#5)).value := by
  have result := compare_many 6 s counter (by decide)
  rw [result.combined, initial, read_differences, differences_zero]
  rfl

end Crypto.BlsFp2Sqrt.RISCV64
