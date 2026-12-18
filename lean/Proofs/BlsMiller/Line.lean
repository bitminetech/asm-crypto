import Reference.BlsMiller
import EthLib.Cryptography.Proofs.Bls.Fp12

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace Crypto.BlsMiller

open EthLib.Cryptography.Bls (Fp2 Fp6 Fp12 lineValue)

theorem product01 (a : Fp6) (x y : Fp2) :
    a.mulBy01 x y = a * ⟨x, y, 0⟩ := by
  apply Fp6.ext <;> simp only [Fp6.mulBy01, Fp6.mul_c0, Fp6.mul_c1, Fp6.mul_c2,
    Fp2.mulByOnePlusI_eq] <;> ring

theorem product1 (a : Fp6) (y : Fp2) : a.mulBy1 y = a * ⟨0, y, 0⟩ := by
  apply Fp6.ext <;> simp only [Fp6.mulBy1, Fp6.mul_c0, Fp6.mul_c1, Fp6.mul_c2,
    Fp2.mulByOnePlusI_eq] <;> ring

/-- Relate EthLib's sparse kernel to the full Fp12 product used by the native line multiplier. -/
theorem sparse_product (f : Fp12) (x y z : Fp2) :
    f.mulLine x y z = f * lineValue x y z := by
  have coeff : (⟨x, y, 0⟩ : Fp6) + ⟨0, z, 0⟩ = ⟨x, y + z, 0⟩ := by
    apply Fp6.ext <;> simp
  apply Fp12.ext <;> simp only [Fp12.mulLine, product01, product1, Fp12.mul_c0, Fp12.mul_c1,
    lineValue, Fp2.zero_eq_zero, coeff]

theorem apply_product (s : Step) (f : Fp12) :
    s.apply f = (s.next, f * s.line) := by
  rw [Step.apply, sparse_product, Step.line]

#print axioms product01
#print axioms product1
#print axioms sparse_product
#print axioms apply_product

end Crypto.BlsMiller
