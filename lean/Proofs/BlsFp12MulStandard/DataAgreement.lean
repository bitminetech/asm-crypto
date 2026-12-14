import Proofs.BlsFp12MulStandard.Flow

namespace Crypto.BlsFp12MulStandard

open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_valid coefficient_inside fp6_bytes_agree element values)

theorem element_agree {m n : Arm64.Memory} {p : Word} (fit : (whole p).Valid)
    (same : ∀ q, (whole p).Contains q → m.cells q = n.cells q) :
    element m p = element n p := by
  have h (i : Fin 2) : readFp6 m (coefficientAt p i) = readFp6 n (coefficientAt p i) :=
    fp6_bytes_agree m n (coefficient_valid fit i) (fun q qIn => same q (coefficient_inside fit i q qIn))
  unfold element
  rw [show readFp6 m p = readFp6 n p by simpa [coefficientAt] using h 0]
  rw [show readFp6 m (p + 288#64) = readFp6 n (p + 288#64) from h 1]

theorem values_agree {m n : Arm64.Memory} {p : Word} (fit : (whole p).Valid)
    (same : ∀ q, (whole p).Contains q → m.cells q = n.cells q) :
    values m p = values n p := by
  have h (i : Fin 2) : readFp6 m (coefficientAt p i) = readFp6 n (coefficientAt p i) :=
    fp6_bytes_agree m n (coefficient_valid fit i) (fun q qIn => same q (coefficient_inside fit i q qIn))
  unfold values
  rw [show readFp6 m p = readFp6 n p by simpa [coefficientAt] using h 0]
  rw [show readFp6 m (p + 288#64) = readFp6 n (p + 288#64) from h 1]

end Crypto.BlsFp12MulStandard
