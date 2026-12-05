import Proofs.BlsFp12CyclotomicSquare.ARMFlow
import Proofs.BlsFp12Mul.Values

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp6Neg (readFp2 readFp6 fullRegion)
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_valid coefficient_inside fp6_bytes_agree
  element values isCanonical toFp12 fromFp12 validated_output recovered_value decoded_values)
open Crypto.BlsFp6Mul (fromFp2 fromFp6)
open EthLib.Cryptography.Bls (Fp12)

theorem element_agree {m n : Arm64.Memory} {p : Word} (fit : (whole p).Valid)
    (same : ∀ q, (whole p).Contains q → m.cells q = n.cells q) :
    element m p = element n p := by
  have h (i : Fin 2) : readFp6 m (coefficientAt p i) = readFp6 n (coefficientAt p i) :=
    fp6_bytes_agree m n (coefficient_valid fit i) (fun q qIn => same q (coefficient_inside fit i q qIn))
  unfold element
  rw [show readFp6 m p = readFp6 n p by simpa [coefficientAt] using h 0]
  rw [show readFp6 m (p + 288#64) = readFp6 n (p + 288#64) from h 1]

theorem values_canonical (m : Arm64.Memory) (p : Word) (a : Fp12)
    (h : values m p = fromFp12 a) : isCanonical m p := by
  intro i
  fin_cases i
  · simpa [coefficientAt] using validated_output (readFp6 m p) a.c0 (congrArg Prod.fst h)
  · exact validated_output (readFp6 m (p + 288#64)) a.c1 (congrArg Prod.snd h)

theorem values_recover (m : Arm64.Memory) (p : Word) (a : Fp12)
    (h : values m p = fromFp12 a) : toFp12 (element m p) = a := by
  have canonical := values_canonical m p a h
  apply EthLib.Cryptography.Bls.Fp12.ext
  · exact recovered_value (readFp6 m p) (by simpa [coefficientAt] using canonical 0) a.c0 (congrArg Prod.fst h)
  · exact recovered_value (readFp6 m (p + 288#64)) (canonical 1) a.c1 (congrArg Prod.snd h)

theorem canonical_values (m : Arm64.Memory) (p : Word) (h : isCanonical m p) :
    values m p = fromFp12 (toFp12 (element m p)) :=
  Prod.ext (decoded_values (readFp6 m p) (by simpa [coefficientAt] using h 0)).symm
    (decoded_values (readFp6 m (p + 288#64)) (h 1)).symm

theorem square_entry (l : BlsFp12CyclotomicSquare.Layout) (m : Arm64.Memory) :
    BlsFp12CyclotomicSquare.ARM64.entryValue l m = toFp12 (element m l.input) := by
  have input (i : Fin 6) : (BlsFp12CyclotomicSquare.Operand.input i).address l =
      l.input + BitVec.ofNat 64 (96 * i.val) := rfl
  simp only [BlsFp12CyclotomicSquare.ARM64.entryValue, BlsFp12CyclotomicSquare.ARM64.memoryValues,
    BlsFp12CyclotomicSquare.ARM64.decode2, input, toFp12, element, BlsFp6Mul.toFp6,
    readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.coefficientRegion]
  simp only [BitVec.add_assoc]
  rfl

theorem square_values (l : BlsFp12CyclotomicSquare.Layout) (m : Arm64.Memory) (q : Fp12)
    (h : ∀ i : Fin 6, (readFp2 m ((BlsFp12CyclotomicSquare.Destination.output i).address l)).values =
      fromFp2 (BlsFp12CyclotomicSquare.coefficients q i)) :
    values m l.result = fromFp12 q := by
  have output (i : Fin 6) : (BlsFp12CyclotomicSquare.Destination.output i).address l =
      l.result + BitVec.ofNat 64 (96 * i.val) := rfl
  simp only [output] at h
  simp only [values, fromFp12, fromFp6, readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.coefficientRegion,
    BlsFp6Neg.Coefficients.values, BlsFp6Neg.coefficientOffset, BitVec.add_assoc]
  exact Prod.ext (Prod.ext (by simpa using h 0) (Prod.ext (h 1) (h 2)))
    (Prod.ext (by simpa using h 3) (Prod.ext (by simpa using h 4) (by simpa using h 5)))

end Crypto.BlsFp12CyclotomicPow.ARM64
