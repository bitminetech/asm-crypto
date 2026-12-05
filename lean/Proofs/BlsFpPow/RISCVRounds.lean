import Proofs.BlsFpPow.RISCVMulRound
import Proofs.BlsFpPow.RISCVScan

namespace Crypto.BlsFpPow.RISCV64

open Crypto.RISCV64 (Addr CPU)

def squared (base : Addr) (site : SquareSite) (s : CPU) : CPU := childOutput base (squareCall site) (execute squareArgs s)

def squares (base : Addr) (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => squared base ⟨n % 4, Nat.mod_lt _ (by decide)⟩ (squares base s n)

set_option maxRecDepth 16000 in
theorem square_prefix {base : Addr} (c : Invocation base) (s : CPU) (power : Nat)
    (current : Accumulator c s power) (pc : s.pc = base + 272#64)
    (images : Images base s) (n : Nat) (bound : n ≤ 4) :
    ∃ events, events.length = n * (Crypto.BlsFpMul.RISCV64.code.length + 4) ∧
      Native base s events (squares base s n) ∧ Accumulator c (squares base s n) (power * 2 ^ n) ∧
      (squares base s n).pc = base + BitVec.ofNat 64 (272 + 10 * n) ∧
      (squares base s n).reg 19#5 = s.reg 19#5 := by
  induction n with
  | zero => exact ⟨[], rfl, .done _, by simpa using current, pc, rfl⟩
  | succ n ih =>
    obtain ⟨_, size, steps, prepared, ready, count⟩ := ih (by omega)
    let site : SquareSite := ⟨n % 4, Nat.mod_lt _ (by decide)⟩
    have offset : squareOffset site = 272 + 10 * n := by
      change 272 + 10 * (n % 4) = _
      rw [Nat.mod_eq_of_lt (by omega : n < 4)]
    obtain ⟨_, length, after, result, further, unchanged⟩ := square_accumulator c site (power * 2 ^ n) prepared
      (by rw [offset]; exact ready) (steps.keep_images images)
    refine ⟨_, ?_, steps.append after, ?_, ?_, unchanged.trans count⟩
    · rw [List.length_append, size, length, Nat.succ_mul]
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact result
    · have resume : 272 + 10 * (n + 1) = squareOffset site + 10 := by rw [offset]; omega
      rw [resume]
      exact further

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem choose_product {base : Addr} (c : Invocation base) {s : CPU} (i : Fin 96) (power : Nat)
    (current : Accumulator c s power) (pc : s.pc = base + 312#64)
    (index : s.reg 19 = BitVec.ofNat 64 i.val) (images : Images base s) :
    ∃ out events, events.length ≤ Crypto.BlsFpMul.RISCV64.code.length + 15 ∧
      Native base s events out ∧ Accumulator c out (power + digit c.exponentWords.value i.val) ∧
      out.pc = base + 364#64 ∧ out.reg 19 = BitVec.ofNat 64 i.val := by
  let e := c.exponentWords.value
  let site := DigitSite.round
  let d := digit e i.val
  let inspected := site.out s
  obtain ⟨next, field, count, expAddr, output, stack, mem⟩ := site.effect s e i index (exponent_word_at c current.frame i)
  have found := current.move (current.frame.pure stack output expAddr mem) mem
  have inspect := digit_path c .round current.frame i index pc images.wrapper images.wrapPlacement
  have named : (observations site.inspection s).length = 8 := rfl
  have natural : inspected.reg 19 = BitVec.ofNat 64 i.val := count.trans index
  by_cases zero : d = 0
  · refine ⟨inspected, _, by rw [named]; omega, Native.ofWrapper inspect, ?_, ?_, natural⟩
    · change Accumulator c inspected (power + d)
      simpa only [zero, Nat.add_zero] using found
    · rw [next, pc]
      change base + 312#64 + 24#64 + (if d == 0 then 28#64 else 4#64) = _
      simp [zero, BitVec.add_assoc]
  · have atCall : inspected.pc = base + BitVec.ofNat 64 340 := by
      rw [next, pc]
      change base + 312#64 + 24#64 + (if d == 0 then 28#64 else 4#64) = _
      simp [zero, BitVec.add_assoc]
    let nibble : Fin 16 := ⟨d, digit_bound ..⟩
    obtain ⟨_, size, product, result, ret, kept⟩ :=
      multiply_accumulator c power nibble found field atCall (images.wrapper_run inspect)
    refine ⟨_, _, ?_, (Native.ofWrapper inspect).append product, result, ret, ?_⟩
    · rw [List.length_append, named, size]
      omega
    · exact kept.trans natural

def roundBudget := 5 * Crypto.BlsFpMul.RISCV64.code.length + 33

set_option maxRecDepth 16000 in
theorem round_step {base : Addr} (c : Invocation base) {s : CPU} (i : Fin 96) (power : Nat)
    (current : Accumulator c s power) (pc : s.pc = base + 272#64)
    (index : s.reg 19 = BitVec.ofNat 64 i.val) (images : Images base s) :
    ∃ out events, events.length ≤ roundBudget ∧
      Native base s events out ∧ Accumulator c out (appendDigit power (digit c.exponentWords.value i.val)) ∧
      out.pc = base + (if i.val = 0 then 370#64 else 272#64) ∧
      (0 < i.val → out.reg 19 = BitVec.ofNat 64 (i.val - 1)) := by
  obtain ⟨_, squaresSize, four, after, ready, count⟩ := square_prefix c s power current pc images 4 (by decide)
  obtain ⟨mid, _, selectedSize, selected, result, latchPC, counter⟩ := choose_product c i (power * 16) after
    ready (count.trans index) (four.keep_images images)
  have before := four.append selected
  have codes := before.keep_images images
  have latch := LatchSite.round.path c latchPC codes.wrapper codes.wrapPlacement
  have latched := latch_effect mid .round i counter
  have value := result.move (result.frame.pure (latched.regs 2#5 (by decide)) (latched.regs 9#5 (by decide))
    (latched.regs 18#5 (by decide)) latched.memory) latched.memory
  refine ⟨_, _, ?_, before.append (Native.ofWrapper latch), value, scan_latch_pc .round i latchPC counter,
    LatchSite.round.next_index i counter⟩
  rw [List.length_append, List.length_append, squaresSize]
  have latchSize : (observations LatchSite.round.code mid).length = 2 := rfl
  rw [latchSize]
  unfold roundBudget
  omega

end Crypto.BlsFpPow.RISCV64
