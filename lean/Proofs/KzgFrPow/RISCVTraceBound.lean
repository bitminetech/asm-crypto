import Proofs.KzgFrPow.RISCVFinish
import Proofs.KzgFrInverse.RISCVTraceBound

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Kzg.FrInverse.RISCV64
open Crypto.X25519.Invert.RISCV64 (Op observations)

private theorem scan_bound (e : ExponentWords) (n : Nat) (s : CPU) :
    (scanEvents e n s).length ≤ 9 * n + 1 := by
  induction n generalizing s with
  | zero => simp [scanEvents]
  | succ n ih =>
    have test : (readExponent TestSite.scan).length = 7 := rfl
    have latch : TestSite.scan.latch.length = 2 := rfl
    rw [scanEvents]
    cases bit : e.value.testBit n
    · by_cases zero : n = 0
      · simp only [bit, Bool.false_eq_true, if_false, if_pos zero, List.length_append, observations_length,
          test, latch, List.length_cons, List.length_nil]
        omega
      · simp only [bit, Bool.false_eq_true, if_false, if_neg zero, List.length_append, observations_length, test, latch]
        have tail := ih (resumed s)
        omega
    · simp only [bit, if_true, observations_length, test]
      omega

def serialBound : Nat := 14 + 59 + (9 * 256 + 1) + 256 * roundBound + 27 + 15

theorem serial_events_bound (s : CPU) : (serialEvents s).length ≤ serialBound := by
  unfold serialEvents beforePowerReturnEvents enterScanEvents entryEvents setupEvents bodyEvents outputEvents
    finishEvents serialBound
  simp only [List.length_append, observations_length, copy_events_length]
  have scan := scan_bound (exponentAt s) 256 (readyScan s)
  have tail := loop_events_bound_for (exponentAt s) (rounds (exponentAt s).value 256) (roundStart s)
  have bounded := rounds_le (exponentAt s).value 256
  have mul := Nat.mul_le_mul_right roundBound bounded
  have p : (frame 64).length = 14 := rfl
  have proA : saveAndCopyCursors.length = 5 := rfl
  have proB : literalAndCopyCursors.length = 5 := rfl
  have output : outputSetup.length = 3 := rfl
  have e2 : (epilogue 64).length = 15 := rfl
  have index : ([initialBit] : List Op).length = 1 := rfl
  omega

end Crypto.Kzg.FrPow.RISCV64
