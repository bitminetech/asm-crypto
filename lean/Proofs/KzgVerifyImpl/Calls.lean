import Proofs.KzgVerifyImpl.Advance
import Proofs.KzgVerifyImpl.Twist
import Proofs.KzgVerifyImpl.Negate
import Reference.BlsG1Add

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (G1 G2 Fp Fr)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.BlsG1Double (readPoint pointValue coordinates)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (fromFp2)
open EthLib.Base.ByteOrder (ofLE)

variable {l : Layout} {k : Stack} {m n : Arm64.Memory} {a : Input}
  {p q r : Word} {x : Fr} {g h : G1 Fp}

theorem ScalarAt.neg (d : ScalarAt m p x)
    (out : KzgFrNeg.Result (readWords m p).bytes (readWords n q).bytes) : ScalarAt n q (-x) := by
  rw [field_words,field_words] at out
  exact ⟨KzgFrNeg.result_canonical out,by rw [negated out,d.decoded]⟩

theorem ScalarAt.canon (d : ScalarAt m p x)
    (out : field n q = FrCanonical.referenceBytes (field m p)) :
    (readLimbs n q).value = x.val := by
  rw [← field_value,out,FrCanonical.referenceBytes,EthLib.Base.ByteOrder.ofLE_toLE,d.decoded]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Fr.val_lt _) (by decide +kernel))

theorem Holds.add (d : Holds m p g) (e : Holds m q h)
    (out : pointValue n r = BlsG1Add.reference (readPoint m p) (readPoint m q)) :
    Holds n r (G1.add g h) := by
  have first : BlsG1Double.decode (readPoint m p) = g := d.decode
  have second : BlsG1Double.decode (readPoint m q) = h := e.decode
  rw [BlsG1Add.reference,first,second] at out
  exact out

theorem Holds.copy (d : Holds m p g) (q : Word) : Holds (copyWords m q p 18) q g :=
  (BlsG1AddAffine.copied_point m q p).trans d

theorem AfterGenP.product (d : AfterGenP l m a)
    (out : pointValue n l.work = coordinates (BlsG1Mul.reference (readLimbs m l.scalar).value
       (BlsG1Double.decode (readPoint m l.p)))) :
    Holds n l.work (BlsG1Mul.reference (-a.y).val G1.generator) := by
  have eq : BlsG1Double.decode (readPoint m l.p) = G1.generator := d.generator.decode
  rw [d.scalar,eq] at out
  exact out

theorem AfterGenQ.product (d : AfterGenQ l m a)
    (out : BlsG2Double.pointValue n l.work = BlsG2Double.coordinates
      (BlsG2Mul.reference (readLimbs m l.scalar).value
        (BlsG2Double.decode (BlsG2Double.readPoint m l.q)))) :
    BlsG2Mul.Holds n l.work (BlsG2Mul.reference (-a.z).val G2.generator) := by
  rw [d.scalar,d.generator.decode_eq] at out
  exact out

theorem AfterMulP.curves (d : AfterMulP l m a) :
    BlsG1Double.onCurve (BlsG1Double.decode (readPoint m l.area)) ∧
    BlsG1Double.onCurve (BlsG1Double.decode (readPoint m l.work)) := by
  have c : BlsG1Double.decode (readPoint m l.area) = a.commitment := d.source.commitment.decode
  have e : BlsG1Double.decode (readPoint m l.work) =
      BlsG1Mul.reference (-a.y).val G1.generator := d.product.decode
  rw [c,e]
  exact ⟨d.source.commitmentCurve,BlsG1Mul.reference_on_curve _ _ (.inr BlsSkToPk.generator_curve)⟩

theorem AfterGenH.neg (d : AfterGenH l m a) (v : Space l k) {base : Word} {depth : Nat}
    (src : (readFp2 m base).values = fromFp2 G2.generator.y)
    (c : BlsCoreVerifyPoint.Child k depth (⟨l.h+96#64,96⟩ : Region) m n)
    (out : (readFp2 n (l.h+96#64)).values = BlsFp2NegStandard.ethlibReference (readFp2 m base).bytes) :
    BlsG2Mul.Holds n l.h (G1.neg G2.generator) := by
  have full := v.saved .h
  rw [l.at_slot] at full
  exact negated_point d.twist (v.layout.extent .h)
    (fun p hit => c.frame p (fun t => full p ⟨Stack.child_in v.room c.bound p t,hit⟩)) src out

theorem AfterMulQ.finish (d : AfterMulQ l m a)
    (out : BlsG2Double.pointValue n l.q =
      BlsG2Add.reference (BlsG2Double.readPoint m l.setup) (BlsG2Double.readPoint m l.work)) :
    BlsG2Mul.Holds n l.q (second a) :=
  d.source.setup.add d.product out

#print axioms ScalarAt.neg
#print axioms ScalarAt.canon
#print axioms Holds.add
#print axioms Holds.copy
#print axioms AfterGenP.product
#print axioms AfterGenQ.product
#print axioms AfterMulP.curves
#print axioms AfterGenH.neg
#print axioms AfterMulQ.finish

end Crypto.Kzg.VerifyImpl
