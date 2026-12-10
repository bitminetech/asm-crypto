import Proofs.BlsFpPow.RISCVStandardSquare

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpPow.RISCV64 (execute)

def squared (base : Addr) (site : SquareSite) (s : CPU) : CPU :=
  childOutput base (squareCall site) (execute (squareArgs site) s)

def squares (base : Addr) (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => squared base ⟨n % 4, Nat.mod_lt _ (by decide)⟩ (squares base s n)

def activeSlot (n : Nat) : Slot := if n % 2 = 0 then 0 else 1

private theorem square_event_count (base : Addr) (site : SquareSite) (s : CPU) :
    (observations (squareArgs site) s ++ productEvents base (squareCall site) (execute (squareArgs site) s)).length =
      Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 4 := by
  rw [List.length_append, product_count]
  have count : (observations (squareArgs site) s).length = 3 := by fin_cases site <;> rfl
  rw [count]
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem square_prefix {base : Addr} (c : Invocation base) (s : CPU) (power : Nat)
    (current : ActiveAccumulator c s 0 power) (pc : s.pc = base + 272#64)
    (images : Images base s) (n : Nat) (bound : n ≤ 4) :
    ∃ events, events.length = n * (Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 4) ∧
      Native base s events (squares base s n) ∧ ActiveAccumulator c (squares base s n) (activeSlot n) (power * 2 ^ n) ∧
      (squares base s n).pc = base + BitVec.ofNat 64 (272 + 10 * n) ∧
      (squares base s n).reg 19#5 = s.reg 19#5 := by
  induction n with
  | zero => exact ⟨[], rfl, .done _, by simpa [activeSlot] using current, pc, rfl⟩
  | succ n ih =>
    obtain ⟨_, size, steps, prepared, ready, count⟩ := ih (by omega)
    let site : SquareSite := ⟨n % 4, Nat.mod_lt _ (by decide)⟩
    have less : n < 4 := by omega
    have input : squareInput site = activeSlot n := by
      change (if (n % 4) % 2 = 0 then (0 : Slot) else 1) = (if n % 2 = 0 then 0 else 1)
      rw [Nat.mod_eq_of_lt less]
    have output : squareOutput site = activeSlot (n + 1) := by
      change (if (n % 4) % 2 = 0 then (1 : Slot) else 0) = (if (n + 1) % 2 = 0 then 0 else 1)
      rw [Nat.mod_eq_of_lt less]
      interval_cases n <;> rfl
    have offset : squareOffset site = 272 + 10 * n := by
      change 272 + 10 * (n % 4) = _
      rw [Nat.mod_eq_of_lt less]
    obtain ⟨after, result, further, unchanged⟩ := square_exact c site (power * 2 ^ n) (input.symm ▸ prepared)
      (by rw [offset]; exact ready) (steps.keep_images images)
    refine ⟨_, ?_, steps.append after, ?_, ?_, unchanged.trans count⟩
    · rw [List.length_append, size, square_event_count, Nat.succ_mul]
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact output ▸ result
    · have resume : 272 + 10 * (n + 1) = squareOffset site + 10 := by rw [offset]; omega
      rw [resume]
      exact further

end Crypto.BlsFpPow.RISCV64.Standard
