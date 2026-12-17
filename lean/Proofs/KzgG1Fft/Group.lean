import Proofs.KzgG1Fft.Tree
import Proofs.BlsG1Mul.Infinity
import Proofs.KzgFrInverse.Scalar

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
namespace Crypto.Kzg.G1Fft

open EthLib.Cryptography.Bls (Fp Fr G1)
open EthLib.Cryptography (FieldOps)
open Crypto.BlsG1Double (onCurve)
open Crypto.BlsG1Add (add_on_curve)
open Crypto.BlsG1Mul (reference_on_curve reference_toPoint reference_zeroz mulNat_zeroz valid_of_finite_onCurve)
open scoped EthLib.Cryptography.Bls.Fp

/-- Raw triples with Z = 0 are permitted, including singular triples. -/
structure Matches (a b : Point) : Prop where
  actual : onCurve a
  expected : onCurve b
  same : G1.toPoint a = G1.toPoint b

variable {a b x y : Point}

private theorem valid (ha : onCurve a) (nz : a.z ≠ 0) : G1.Valid a :=
  valid_of_finite_onCurve a nz (ha.resolve_left nz)

private theorem curve (ha : G1.Valid a) : onCurve a := by
  right
  apply Fp.toZMod.injective
  simpa only [map_pow, map_add, map_mul, map_ofNat, G1.rep_x, G1.rep_y, G1.rep_z] using
    G1.valid_equation ha

private theorem infinity (h : a.z = 0) : G1.toPoint a = 0 :=
  G1.Law.toPoint_of_isZero Fp.embedding 4 (P := a) (Fp.isZero_iff.mpr h)

private theorem zero_iff (ha : onCurve a) : a.z = 0 ↔ G1.toPoint a = 0 := by
  refine ⟨infinity,fun h => ?_⟩
  by_contra nz
  exact nz (Fp.isZero_iff.mp ((G1.isInfinity_eq_true_iff_toPoint_eq_zero (valid ha nz)).mpr h))

theorem Matches.projective (h : Matches a b) : G1.projectiveEq a b = true := by
  have iff : a.z = 0 ↔ b.z = 0 := by rw [zero_iff h.actual,zero_iff h.expected,h.same]
  by_cases z : a.z = 0
  · rw [G1.projectiveEq,if_pos (show FieldOps.isZero a.z = true from Fp.isZero_iff.mpr z)]
    exact Fp.isZero_iff.mpr (iff.mp z)
  exact (G1.Law.projectiveEq_eq_true_iff_toPoint_eq Fp.embedding 4
    (valid h.actual z) (valid h.expected (mt iff.mpr z))).mpr h.same

private theorem sum (ha : onCurve a) (hb : onCurve b) :
    G1.toPoint (a.add b) = G1.toPoint a + G1.toPoint b := by
  by_cases za : a.z = 0
  · rw [G1.add,if_pos (show FieldOps.isZero a.z = true from Fp.isZero_iff.mpr za),infinity za,zero_add]
  by_cases zb : b.z = 0
  · have ne : ¬FieldOps.isZero a.z = true := mt Fp.isZero_iff.mp za
    rw [G1.add,if_neg ne,if_pos (show FieldOps.isZero b.z = true from Fp.isZero_iff.mpr zb),infinity zb,add_zero]
  exact G1.toPoint_add (valid ha za) (valid hb zb)

theorem Matches.add (p : Matches a b) (q : Matches x y) : Matches (a.add x) (b.add y) :=
  ⟨add_on_curve a x p.actual q.actual,add_on_curve b y p.expected q.expected,by
    rw [sum p.actual q.actual,sum p.expected q.expected,p.same,q.same]⟩

private theorem negative (h : onCurve a) : onCurve a.neg ∧ G1.toPoint a.neg = - G1.toPoint a := by
  by_cases z : a.z = 0
  · have z' : a.neg.z = 0 := z
    exact ⟨.inl z',by rw [infinity z',infinity z,neg_zero]⟩
  exact ⟨curve (G1.valid_neg (valid h z)),G1.toPoint_neg (valid h z)⟩

theorem Matches.neg (p : Matches a b) : Matches a.neg b.neg :=
  ⟨(negative p.actual).1,(negative p.expected).1,by rw [(negative p.actual).2,(negative p.expected).2,p.same]⟩

private theorem native_product (k : Nat) (h : onCurve a) (fit : k < 2^256) :
    G1.toPoint (Crypto.BlsG1Mul.reference k a) = k • G1.toPoint a := by
  by_cases z : a.z = 0
  · rw [infinity (reference_zeroz k a z),infinity z,nsmul_zero]
  rw [reference_toPoint k a (valid h z) fit,G1.toPoint_mulNat (valid h z)]

private theorem product_spec (r : Fr) (h : onCurve a) :
    onCurve (a.mul r) ∧ G1.toPoint (a.mul r) = r.val • G1.toPoint a := by
  by_cases z : a.z = 0
  · have out : (a.mul r).z = 0 := mulNat_zeroz r.val a z
    exact ⟨.inl out,by rw [infinity out,infinity z,nsmul_zero]⟩
  exact ⟨curve (G1.valid_mul (valid h z) r),G1.toPoint_mul (valid h z) r⟩

theorem Matches.mul (p : Matches a b) (r : Fr) :
    Matches (Crypto.BlsG1Mul.reference r.val a) (b.mul r) := by
  have fit := Nat.lt_trans (Fr.val_lt r) (by decide : Fr.modulus < 2^256)
  exact ⟨reference_on_curve r.val a p.actual,(product_spec r p.expected).1,by
    rw [native_product _ p.actual fit,(product_spec r p.expected).2,p.same]⟩

#print axioms Matches.projective
#print axioms Matches.mul
end Crypto.Kzg.G1Fft
