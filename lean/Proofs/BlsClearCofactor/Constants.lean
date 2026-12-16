import Reference.BlsClearCofactor
import Proofs.BlsG2MulNegX.Curve
import Proofs.BlsPsi.Arithmetic

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

namespace Crypto.BlsClearCofactor

open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp Fp2 G1 G2 blsX)
open EthLib.Cryptography.Bls.HashToCurve (c1Psi c2Psi c1Psi2 psi psi2 mulNegX clearCofactor)
open Crypto.BlsG2Mul (Valid toPoint twist two_ne)
open Crypto.BlsG2MulNegX (positive negative)

open Crypto.BlsFp6Mul (fromFp2 fromFp product fp2_mul)

private theorem injective : Function.Injective (fromFp2 : Fp2 → Nat × Nat) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change (fromFp a,fromFp b) = (fromFp c,fromFp d) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  rw [BlsFpSqrt.fromFp_injective h₁,BlsFpSqrt.fromFp_injective h₂]

theorem twist_scale : (c2Psi : Fp2)^2 = (c1Psi : Fp2)^3 := by
  apply injective
  rw [pow_succ _ 2, pow_two, pow_two, fp2_mul, fp2_mul, fp2_mul,
    BlsPsi.x_constant,BlsPsi.y_constant]
  decide +kernel

theorem twist_coefficient : (c2Psi : Fp2)^2 * (G2.bTwist : Fp2).conjugate = G2.bTwist := by
  apply injective
  rw [pow_two,fp2_mul,fp2_mul,BlsPsi.y_constant]
  decide +kernel

theorem psi2_scale : (c1Psi2 : Fp2)^3 = 1 := by
  have code : fromFp2 (c1Psi2 : Fp2) = (BlsPsi2.scalar,0) := by
    exact Prod.ext BlsPsi2.scalar_binding (by change fromFp (0 : Fp) = 0;decide +kernel)
  apply injective
  rw [pow_succ _ 2,pow_two,fp2_mul,fp2_mul,code]
  decide +kernel

#print axioms twist_scale
#print axioms twist_coefficient
#print axioms psi2_scale
end Crypto.BlsClearCofactor
