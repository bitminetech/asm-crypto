import Proofs.KzgVerifyImpl.NegStep
import Proofs.KzgVerifyImpl.Literal

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Within aligned_plus)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (fromFp2)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open EthLib.Cryptography.Bls (G2)
open Crypto.BlsG2Uncompress (packed)

variable {l : Layout} {k : Stack} {m n : Arm64.Memory} {arg : Input} {xy : Word}

def ordinate (p : Word) : Region := ⟨p + 96#64,96⟩

theorem Layout.Valid.ordinateSpace (v : l.Valid) :
    (ordinate l.h).Valid ∧ Within (ordinate l.h) (l.slot .h) ∧
    (l.h + 96#64).toNat % 8 = 0 := by
  rw [l.at_slot]
  exact ⟨slice_valid ⟨l.h,288⟩ 96 96 (v.extent .h) (by change 192 ≤ 288;decide) (by decide),
    slice_inside ⟨l.h,288⟩ 96 96 (v.extent .h) (by change 192 ≤ 288;decide) (by decide),
    aligned_plus (v.aligned .h) (show 96 % 8 = 0 by decide)⟩

structure TwistInput (l : Layout) (k : Stack) (m : Arm64.Memory) (xy : Word) : Prop where
  valid : (ordinate xy).Valid
  separate : (ordinate l.h).Disjoint (ordinate xy)
  stack : k.full.Disjoint (ordinate xy)
  value : (readFp2 m (xy+96#64)).values = fromFp2 G2.generator.y

theorem Constant.input {one : Word} (v : l.Valid) (h : Constant l k ⟨xy,192⟩)
    (x : Twist m xy one) : TwistInput l k m xy := by
  have sub : Within (ordinate xy) ⟨xy,192⟩ :=
    slice_inside ⟨xy,192⟩ 96 96 h.valid (by change 192 ≤ 192;decide) (by decide)
  exact ⟨slice_valid ⟨xy,192⟩ 96 96 h.valid (by change 192 ≤ 192;decide) (by decide),
    fun p q => h.work p ⟨v.inside .h p (v.ordinateSpace.2.1 p q.1),sub p q.2⟩,
    fun p q => h.stack p ⟨q.1,sub p q.2⟩,x.y⟩

theorem TwistInput.canonical (h : TwistInput l k m xy) : (readFp2 m (xy+96#64)).canonical := by
  have small : (readFp2 m (xy+96#64)).values.1 < BlsFpNeg.modulus ∧
      (readFp2 m (xy+96#64)).values.2 < BlsFpNeg.modulus := by
    rw [h.value]
    have f (z : EthLib.Cryptography.Bls.Fp) : BlsFp6Mul.fromFp z < BlsFpNeg.modulus := z.lt
    exact ⟨f _,f _⟩
  exact small

theorem TwistInput.finish {depth : Nat} (h : TwistInput l k m xy) (v : Space l k)
    (d : Data l m arg .genH)
    (c : BlsCoreVerifyPoint.Child k depth (ordinate l.h) m n)
    (out : (readFp2 n (l.h+96#64)).bytes =
      packed (BlsFp2NegStandard.reference (readFp2 m (xy+96#64)).bytes)) :
    Trail l k m n ∧ Data l n arg .negH := by
  have u := Update.child v c v.layout.ordinateSpace.2.1
  refine ⟨u.toTrail,AfterGenH.advance d v u (AfterGenH.neg d v h.value c ?_)⟩
  have coord : (readFp2 m (xy+96#64)).bytes = BlsG2Uncompress.coordinate G2.generator.y :=
    BlsHashToG2Point.equal_coordinate ((BlsG2Double.bytes_value _).trans
      (h.value.trans (BlsG2Uncompress.coordinate_value _).symm))
  rw [coord,BlsG2Uncompress.neg_eq,BlsG2Uncompress.packed_eq] at out
  rw [neg_reference _ _ h.value]
  have e := BlsG2Double.bytes_value (readFp2 n (l.h+96#64))
  rw [out] at e
  exact e.symm.trans (BlsG2Uncompress.coordinate_value _)

#print axioms Layout.Valid.ordinateSpace
#print axioms Constant.input
#print axioms TwistInput.canonical
#print axioms TwistInput.finish

end Crypto.Kzg.VerifyImpl
