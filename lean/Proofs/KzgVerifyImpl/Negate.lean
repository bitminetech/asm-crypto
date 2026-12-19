import Proofs.KzgVerifyImpl.Packet
import Proofs.BlsG2Uncompress.Arithmetic
import Proofs.BlsCoreVerifyPoint.ExactOutput

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open Crypto.BlsFp6Mul (fromFp2 toFp2)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsG2Double (pointRegion pointValue coordinates)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.BlsFp2NegStandard (ethlibReference)

variable {m n : Arm64.Memory} {p src : Word}

theorem neg_reference (v : Crypto.BlsFp2Add.Coefficients) (x : Fp2) (h : v.values = fromFp2 x) :
    ethlibReference v.bytes = fromFp2 (-x) := by
  have coord : v.bytes = BlsG2Uncompress.coordinate x :=
    BlsHashToG2Point.equal_coordinate ((BlsG2Double.bytes_value v).trans
      (h.trans (BlsG2Uncompress.coordinate_value x).symm))
  have valid := BlsG2Uncompress.coordinate_valid x
  rw [coord,← BlsFp2NegStandard.reference_eq_ethlib _ valid.1 valid.2]
  exact BlsG2Uncompress.neg_eq x

theorem negated_point {q : G2} (init : BlsG2Mul.Holds m p q)
    (v : (pointRegion p).Valid) (keep : ∀ a, (pointRegion p).Contains a →
      ¬(⟨p+96#64,96⟩ : Region).Contains a → n.cells a = m.cells a)
    (source : (readFp2 m src).values = fromFp2 q.y)
    (out : (readFp2 n (p+96#64)).values = ethlibReference (readFp2 m src).bytes) :
    BlsG2Mul.Holds n p (G1.neg q) := by
  have x : readFp2 n p = readFp2 m p := by
    have sub := slice_inside _ 0 96 v (by change _ ≤ 288; decide) (by decide)
    have fit := slice_valid _ 0 96 v (by change _ ≤ 288; decide) (by decide)
    have sep := Crypto.HMACSHA256.regionSlices_disjoint _ 0 96 96 96 v (by decide) (by change _ ≤ 288; decide)
    simp only [Crypto.BlsFp12Conjugate.slice,Crypto.HMACSHA256.regionSlice,pointRegion,
      BitVec.add_zero] at sub fit sep
    exact fp2_bytes_agree _ _ fit (fun a h => keep a (sub a h) (fun b => sep a ⟨h,b⟩))
  have z : readFp2 n (p+192#64) = readFp2 m (p+192#64) := by
    have sub := slice_inside _ 192 96 v (by change _ ≤ 288; decide) (by decide)
    have fit := slice_valid _ 192 96 v (by change _ ≤ 288; decide) (by decide)
    have sep := Crypto.HMACSHA256.regionSlices_disjoint _ 96 96 192 96 v (by decide) (by change _ ≤ 288; decide)
    exact fp2_bytes_agree _ _ fit (fun a h => keep a (sub a h) (fun b => sep a ⟨b,h⟩))
  unfold BlsG2Mul.Holds pointValue coordinates at init ⊢
  rw [x,z,out,neg_reference _ _ source]
  obtain ⟨hx,_,hz⟩ := Prod.mk.inj init |>.imp_right Prod.mk.inj
  rw [hx,hz]
  rfl

#print axioms neg_reference
#print axioms negated_point

end Crypto.Kzg.VerifyImpl
