import Proofs.BlsFpPow.Digits
import EthLib.Cryptography.Proofs.Montgomery

namespace Crypto.BlsFpPow

open Crypto.BlsFp6Mul (toFp fromFp)
open Crypto.BlsFpNeg (FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography (Montgomery)
open EthLib.Cryptography.Bls (Fp)

theorem power_zero (a : Fp) : Fp.powNat a 0 = 1 := by
  apply Montgomery.toZMod_injective
  rw [show Fp.powNat a 0 = a ^ (0 : Nat) from rfl, Montgomery.toZMod_pow, pow_zero, Montgomery.toZMod_one]

theorem power_successor (a : Fp) (n : Nat) : Fp.powNat a n * a = Fp.powNat a (n + 1) := by
  apply Montgomery.toZMod_injective
  change Montgomery.toZMod ((a ^ n) * a) = Montgomery.toZMod (a ^ (n + 1))
  simp [Montgomery.toZMod_mul, Montgomery.toZMod_pow, pow_succ]

def squareFour (a : Fp) : Fp :=
  let squared := a * a
  let fourth := squared * squared
  let eighth := fourth * fourth
  eighth * eighth

theorem square_four (a : Fp) (n : Nat) :
    squareFour (Fp.powNat a n) = Fp.powNat a (n * 16) := by
  apply Montgomery.toZMod_injective
  change Montgomery.toZMod (squareFour (a ^ n)) = Montgomery.toZMod (a ^ (n * 16))
  simp only [squareFour, Montgomery.toZMod_mul, Montgomery.toZMod_pow]
  rw [pow_mul]
  ring

def stepWindow (base accumulator : Fp) (next : Nat) : Fp :=
  if next = 0 then squareFour accumulator else squareFour accumulator * Fp.powNat base next

theorem step_window (base : Fp) (accumulator next : Nat) :
    stepWindow base (Fp.powNat base accumulator) next =
      Fp.powNat base (appendDigit accumulator next) := by
  unfold stepWindow appendDigit
  rw [square_four]
  split
  · rename_i zero
    rw [zero, Nat.add_zero]
  · apply Montgomery.toZMod_injective
    change Montgomery.toZMod ((base ^ (accumulator * 16)) * (base ^ next)) =
      Montgomery.toZMod (base ^ (accumulator * 16 + next))
    simp [Montgomery.toZMod_mul, Montgomery.toZMod_pow, pow_add]

theorem run_digits (base : Fp) (digits : List Nat) (accumulator : Nat) :
    digits.foldl (stepWindow base) (Fp.powNat base accumulator) =
      Fp.powNat base (digits.foldl appendDigit accumulator) := by
  induction digits generalizing accumulator with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.foldl_cons, step_window]
    exact ih _

theorem run_scanned (base : Fp) (exponent : Nat) (fits : exponent < 16 ^ 96) :
    (digitsFromHigh exponent (rounds exponent 96)).foldl (stepWindow base) 1 =
      Fp.powNat base exponent := by
  rw [← power_zero base, run_digits, scanned_digits _ fits]

end Crypto.BlsFpPow
