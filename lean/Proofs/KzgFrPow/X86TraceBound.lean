import Proofs.KzgFrPow.X86Finish
import Proofs.KzgFrInverse.X86TraceBound

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Kzg.FrInverse.X86_64
open Crypto.HMACSHA256.X86_64 (returnCode)

private theorem scan_bound (e : ExponentWords) (n : Nat) (s : Cpu) :
    (scanEvents e n s).length ≤ 9 * n + 1 := by
  induction n generalizing s with
  | zero => simp [scanEvents]
  | succ n ih =>
    have test : TestKind.scan.code.length = 7 := by decide
    have latch : TestKind.scan.latch.length = 2 := by decide
    rw [scanEvents]
    cases bit : e.value.testBit n
    · by_cases zero : n = 0
      · simp only [bit, Bool.false_eq_true, if_false, if_pos zero, List.length_append, public_length,
          test, latch, List.length_cons, List.length_nil]
        omega
      · simp only [bit, Bool.false_eq_true, if_false, if_neg zero, List.length_append, public_length, test, latch]
        have tail := ih (resumedScan s)
        omega
    · simp only [bit, if_true, public_length, test]
      omega

def stepBound : Nat :=
  powerFrame.length + basePrep.length + onePrep.length + (9 * 256 + 1) + 256 * roundBound +
    outputSetup.length + (returnCode 72#64 4).length

theorem serial_bound (s : Cpu) : (serialEvents s).length ≤ stepBound := by
  simp only [serialEvents, throughOutputEvents, initEvents, bodyEvents, outputEvents, finishEvents,
    List.length_append, public_length, stepBound]
  have scan := scan_bound (exponentAt s) 256 (initialized s)
  have tail := loop_bound_for (exponentAt s) (rounds (exponentAt s).value 256) (roundStart s)
  have bounded := rounds_le (exponentAt s).value 256
  have mul := Nat.mul_le_mul_right roundBound bounded
  omega

end Crypto.Kzg.FrPow.X86_64
