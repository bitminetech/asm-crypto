import Proofs.KzgFrPow.RISCVFinish

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Kzg.FrInverse.RISCV64 (copyLoop)

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op observations)

theorem observations_length (ops : List Op) (s : CPU) :
    (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp [observations, ih]

private theorem product_observations_length (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    (Crypto.Poly1305.RISCV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp [Crypto.Poly1305.RISCV64.observations, ih]

theorem ProductSite.events_length (site : ProductSite) (s : CPU) :
    (site.events s).length = 4 + Crypto.Kzg.FrMul.RISCV64.program.length := by
  unfold ProductSite.events
  simp only [List.length_append, observations_length, product_observations_length]
  have prefixLength : site.callCode.length = 4 := by cases site <;> rfl
  rw [prefixLength]

theorem copy_events_length (n : Nat) (s : CPU) : (copyEvents n s).length = 6 * n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [copyEvents, List.length_append, observations_length, ih, Nat.mul_succ]
    change 6 + 6 * n = 6 * n + 6
    omega

def roundBound : Nat := 2 * (4 + Crypto.Kzg.FrMul.RISCV64.program.length) + 38

theorem round_events_bound (s : CPU) (bit : Bool) : (roundEvents s bit).length ≤ roundBound := by
  unfold roundEvents selectedEvents squareSelectionEvents roundBound
  cases bit <;> simp only [Bool.false_eq_true, if_false, if_true, List.length_append, ProductSite.events_length,
    observations_length, copy_events_length]
  all_goals have a : (readExponent TestSite.round).length = 7 := rfl
  all_goals have b : TestSite.round.latch.length = 2 := rfl
  all_goals simp only [a, b, squareCursors, List.length_cons, List.length_nil]
  all_goals omega

theorem loop_events_bound_for (e : ExponentWords) (n : Nat) (s : CPU) : (loopEventsFor e n s).length ≤ n * roundBound := by
  induction n generalizing s with
  | zero => simp only [loopEventsFor, List.length_nil, Nat.zero_mul, le_refl]
  | succ n ih =>
    simp only [loopEventsFor, List.length_append, Nat.succ_mul]
    have first := round_events_bound s (e.value.testBit n)
    have remaining := ih (roundResult s (e.value.testBit n))
    omega

theorem scan_events_bound (e : ExponentWords) (n : Nat) (s : CPU) : (scanEvents e n s).length ≤ n * 10 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h := ih (resumed s)
    cases c : e.value.testBit n <;> cases n <;>
      simp only [scanEvents, c, if_true, Bool.false_eq_true, if_false, List.length_append, observations_length,
        show (readExponent TestSite.scan).length = 7 from rfl, show TestSite.scan.latch.length = 2 from rfl,
        List.length_cons, List.length_nil, Nat.succ_ne_zero] at *
    all_goals omega

def serialBound : Nat := 2700 + 256 * roundBound

set_option maxRecDepth 8192 in
theorem serial_events_bound (s : CPU) : (serialEvents s).length ≤ serialBound := by
  have loop := loop_events_bound_for (exponentAt s) (rounds (exponentAt s).value 256)
    (scanOutput (exponentAt s) (readyScan s))
  have bounded := Nat.mul_le_mul_right roundBound (rounds_le (exponentAt s).value 256)
  have scan := scan_events_bound (exponentAt s) 256 (readyScan s)
  unfold serialEvents beforePowerReturnEvents enterScanEvents entryEvents setupEvents callerBodyEvents bodyEvents
    callerOutputEvents outputEvents finishEvents serialBound
  simp only [List.length_append, observations_length, copy_events_length,
    show (frame 96).length = 14 from rfl, show saveAndCopyCursors.length = 5 from rfl,
    show literalAndCopyCursors.length = 5 from rfl, show outputSetup.length = 3 from rfl,
    show (epilogue 96).length = 15 from rfl, List.length_cons, List.length_nil]
  omega

end Crypto.Kzg.FrPow.RISCV64
