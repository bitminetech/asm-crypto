import Proofs.BlsFpPow.ARMWindowRound
import Proofs.BlsFpPow.ARMZero

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (savedRegister)

set_option maxRecDepth 15000 in
theorem run_rounds {base : Word} (c : Invocation base) (s : State) (left n : Nat)
    (fits : left ≤ 96) (a : RoundEntry c s left n)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem) (multiply : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧
      RoundEntry c out 0 ((digitsFromHigh c.exponentWords.value left).foldl appendDigit n) := by
  induction left generalizing s n with
  | zero => exact ⟨s, [], .nil _ a.accum.frame.active, a⟩
  | succ left ih =>
    obtain ⟨mid, early, first, known⟩ := execute_round c a (by omega) fits wrapper multiply
    rw [Nat.succ_sub_one] at known
    obtain ⟨out, late, rest, closed⟩ := ih mid _ (by omega) known (first.keeps_code wrapper) (first.keeps_code multiply)
    exact ⟨out, early ++ late, first.append rest, closed⟩

theorem fold_initial_digit (e : Nat) (notZero : rounds e 96 ≠ 0) (fits : e < 16 ^ 96) :
    (digitsFromHigh e (rounds e 96 - 1)).foldl appendDigit (digit e (rounds e 96 - 1)) = e := by
  let below := rounds e 96 - 1
  have exactCount : below + 1 = rounds e 96 := Nat.sub_add_cancel (Nat.pos_of_ne_zero notZero)
  have folded : (digitsFromHigh e (below + 1)).foldl appendDigit 0 = e := by
    rw [exactCount]
    exact scanned_digits e fits
  rw [digitsFromHigh, List.foldl_cons, appendDigit, Nat.zero_mul, Nat.zero_add] at folded
  exact folded

set_option maxRecDepth 16000 in
theorem serial_accumulator {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧
      Accumulator c out c.exponentWords.value ∧ out.pc = base + 404#64 := by
  obtain ⟨s, early, head, scanned⟩ := enter_scan c
  let e := c.exponentWords.value
  have fits : e < 16 ^ 96 := exponent_value_fits c.exponentWords
  by_cases isZero : rounds e 96 = 0
  · obtain ⟨_, scan⟩ := scanned.scan
    have pc : s.pc = base + 184#64 := by
      simpa only [← show e = c.exponentWords.value from rfl, isZero, if_true] using scan.pc
    obtain ⟨out, rest, zero, accumulated, endPC⟩ := zero_accumulator c scanned pc (head.keeps_code c.wrapperLoaded)
    have noDigits := scanned_digits e fits
    rw [isZero] at noDigits
    have eZero : 0 = e := noDigits
    have value : Accumulator c out e := eZero ▸ accumulated
    exact ⟨out, early ++ rest, head.append zero, value, endPC⟩
  · obtain ⟨ready, initialEvents, loaded, entry⟩ := initialize_accumulator c scanned isZero (head.keeps_code c.wrapperLoaded)
    have forward := head.append loaded
    let below := rounds e 96 - 1
    have extent : below ≤ 96 := by
      have := rounds_le e 96
      unfold below
      omega
    obtain ⟨out, rest, loop, finished⟩ := run_rounds c ready below (digit e below) extent entry
      (forward.keeps_code c.wrapperLoaded) (forward.keeps_code c.productLoaded)
    have value : Accumulator c out e := (fold_initial_digit e isZero fits) ▸ finished.accum
    exact ⟨out, (early ++ initialEvents) ++ rest, forward.append loop, value, finished.pc⟩

structure SerialResult {base : Word} (c : Invocation base) (out : State) : Prop where
  result : (readWords out.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value
  pc : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  frame : ∀ p, ¬(fullStack c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 15000 in
theorem serial {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ SerialResult c out := by
  obtain ⟨ready, initial, primary, accumulator, pc⟩ := serial_accumulator c
  obtain ⟨out, ending, last, output⟩ := write_output c accumulator.frame pc (primary.keeps_code c.wrapperLoaded)
  have value := (congrArg Crypto.BlsFpNeg.Words.value output.value).trans accumulator.value
  exact ⟨out, initial ++ ending, primary.append last, value, output.pc, output.stack, output.live, output.saved, output.memory⟩

end Crypto.BlsFpPow.ARM64
