import Models.BlsFp12FrobeniusTable
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFp12Frobenius

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Mul (fp2_mul fromFp2 product)
open EthLib.Cryptography (BaseField)
open EthLib.Cryptography.Bls (Fp Fp2 Fp12)

set_option exponentiation.threshold 512

def onePair : Nat × Nat := (2^384 % modulus, 0)

def pairPower (base : Nat × Nat) (e : Nat) : Nat × Nat :=
  if e = 0 then onePair
  else
    let half := pairPower (product base base) (e / 2)
    if e % 2 = 1 then product base half else half
termination_by e
decreasing_by omega

theorem one_encoded : fromFp2 (EthLib.Cryptography.Fp2.one : Fp2) = onePair := by
  decide +kernel

theorem montgomery_power (base : Fp2) (e : Nat) :
    fromFp2 (EthLib.Cryptography.Fp2.powNat base e) = pairPower (fromFp2 base) e := by
  rw [EthLib.Cryptography.Fp2.powNat, pairPower]
  by_cases empty : e = 0
  · simp only [empty, if_pos, one_encoded]
  · simp only [empty, if_false]
    have halves := montgomery_power (base * base) (e/2)
    rw [fp2_mul] at halves
    split
    · rw [fp2_mul, halves]
    · exact halves
termination_by e
decreasing_by omega

def gamma : Fp2 := Fp12.frobeniusCoeff

def basisPowers : Fin 6 → Fp2
  | 0 => EthLib.Cryptography.Fp2.one
  | 1 => gamma
  | 2 => gamma * gamma
  | 3 => (gamma * gamma) * gamma
  | 4 => (gamma * gamma) * (gamma * gamma)
  | 5 => ((gamma * gamma) * gamma) * (gamma * gamma)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 18000 in
theorem gamma_encoded : fromFp2 gamma = (table 1).values := by
  unfold gamma Fp12.frobeniusCoeff
  rw [montgomery_power]
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem powers_encoded (i : Fin 6) : fromFp2 (basisPowers i) = (table i).values := by
  fin_cases i <;> simp only [basisPowers, fp2_mul, gamma_encoded, one_encoded] <;> decide +kernel

theorem table_canonical (i : Fin 6) : (table i).canonical := by
  fin_cases i <;> unfold Crypto.BlsFp2Add.Coefficients.canonical <;> decide +kernel

end Crypto.BlsFp12Frobenius
