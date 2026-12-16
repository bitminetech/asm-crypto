import Proofs.KzgQuotientInDomain.Reduction

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography (Montgomery)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (suffix)

theorem diagonal (z : Fr) : encodeValue (denom z z) = 0 := by
  have h : z - z = Fr.zero := by
    apply Montgomery.toZMod_injective
    rw [Montgomery.toZMod_sub,sub_self]
    exact Montgomery.toZMod_zero.symm
  rw [denom,h,Fr.mul_zero]
  exact BatchInverse.encode_zero

def compatible (z w v : Fr) : Prop := w = z → v = Fr.zero

theorem diagonal_inverse (z pre : Fr) (ws : List Fr) :
    List.Forall₂ (compatible z) ws (suffix pre (denominators z ws)).1 := by
  unfold denominators
  induction ws generalizing pre with
  | nil => exact .nil
  | cons w ws ih =>
    rw [List.map_cons]
    by_cases h : encodeValue (denom z w) = 0
    · rw [BatchInverse.skip _ _ _ h]
      exact .cons (fun _ => rfl) (ih pre)
    · rw [BatchInverse.multiply _ _ _ h]
      refine .cons ?_ (ih _)
      intro e
      subst w
      exact False.elim (h (diagonal z))

theorem advance (z y r w p v : Fr) (ws ps vs : List Fr) (h : compatible z w v) :
    sum z y r (w::ws) (p::ps) (v::vs) = sum z y (r + ((p-y)*w)*v) ws ps vs := by
  by_cases eq : encodeValue w = encodeValue z
  · rw [skip _ _ _ _ _ _ _ _ _ eq,h (beq_iff_eq.mp ((same w z).mp eq)),Fr.mul_zero,Fr.add_zero]
  · exact include_term _ _ _ _ _ _ _ _ _ eq

#print axioms diagonal_inverse
#print axioms advance
end Crypto.Kzg.QuotientInDomain
