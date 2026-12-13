import Proofs.BlsPsi2.ARMInvocation

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline
open Crypto.BlsFp2Mul (coeffs)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)

namespace Scale
export Crypto.BlsFp2MulFpStandard.ARM64
  (Call Routes clipped ambient_result paired_trace left right dst stack pool scope values memInput scalarInput)
end Scale

abbrev scaleInput := Crypto.BlsFp2MulFpStandard.ARM64.left
abbrev scaleOutput := Crypto.BlsFp2MulFpStandard.ARM64.dst
abbrev scaleScalar := Crypto.BlsFp2MulFpStandard.ARM64.right

theorem words_view (scope : BorrowScope) (m : Arm64.Memory) (p : Address) :
    readWords (restrictMem scope m) p = readWords m p := by
  simp only [readWords,restricted_read64]

theorem coeffs_view (scope : BorrowScope) (m : Arm64.Memory) (p : Address) :
    coeffs (restrictMem scope m) p = coeffs m p := by
  simp only [coeffs,words_view]

end Crypto.BlsPsi2.ARM64
