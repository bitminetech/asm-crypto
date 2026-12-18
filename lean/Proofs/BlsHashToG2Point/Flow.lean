import Proofs.BlsHashToG2Point.Fields
import Proofs.BlsHashToG2Point.PointMap

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 750000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

set_option backward.isDefEq.respectTransparency true
open Crypto.Baseline (Address)
open Crypto.BlsG2Double (pointValue readPoint decode onCurve)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsG2Mul (Holds Canonical)

variable {l : Layout} {m n : Arm64.Memory} {code : Address} {a b : Fp2 × Fp2}

def Layout.swu (l : Layout) (i : Fin 2) (m n : Arm64.Memory) (code : Address) :=
  SwuResult m n (l.addr (.u i)) (l.addr (.xy i)) code ∧ Keeps l m n (.xy i)

def Layout.iso (l : Layout) (i : Fin 2) (m n : Arm64.Memory) :=
  let xy := affine m (l.addr (.xy i))
  pointValue n (l.addr (.q i)) = BlsIsoMapG2.referenceValue xy.1 xy.2 ∧ Keeps l m n (.q i)

def Layout.added (l : Layout) (m n : Arm64.Memory) :=
  pointValue n (l.addr .sum) = BlsG2Add.reference (readPoint m (l.addr (.q 0))) (readPoint m (l.addr (.q 1)))

def Layout.cleared (l : Layout) (m n : Arm64.Memory) :=
  Holds n l.point (BlsClearCofactor.reference (decode (readPoint m (l.addr .sum))))

structure First (l : Layout) (m : Arm64.Memory) (a : Fp2 × Fp2) : Prop where
  hit : simpleSwu (l.param 0) = .ok a
  xy : Affine m (l.addr (.xy 0)) a
  ready : l.ready m 1

structure Roots (l : Layout) (a b : Fp2 × Fp2) : Prop where
  first : simpleSwu (l.param 0) = .ok a
  second : simpleSwu (l.param 1) = .ok b

structure Both (l : Layout) (m : Arm64.Memory) (a b : Fp2 × Fp2) : Prop extends Roots l a b where
  left : Affine m (l.addr (.xy 0)) a
  right : Affine m (l.addr (.xy 1)) b

structure OneImage (l : Layout) (m : Arm64.Memory) (a b : Fp2 × Fp2) : Prop extends Roots l a b where
  left : Holds m (l.addr (.q 0)) (isoMapG2 a.1 a.2)
  right : Affine m (l.addr (.xy 1)) b

structure Images (l : Layout) (m : Arm64.Memory) (a b : Fp2 × Fp2) : Prop extends Roots l a b where
  left : Holds m (l.addr (.q 0)) (isoMapG2 a.1 a.2)
  right : Holds m (l.addr (.q 1)) (isoMapG2 b.1 b.2)

structure Added (l : Layout) (m : Arm64.Memory) (a b : Fp2 × Fp2) : Prop extends Roots l a b where
  value : Holds m (l.addr .sum) (sum a b)

theorem Fields.first (v : l.Valid) (h : Fields l m 4) (r : l.swu 0 m n code)
    (hit : simpleSwu (l.param 0) = .ok a) : code = 0#64 ∧ First l n a := by
  obtain ⟨zero,xy⟩ := r.1.ok (h.ready 0) hit
  have same := r.2.same (b := .u 1) v (v.ordered (by change 352+96 ≤ 448; decide))
  refine ⟨zero,hit,xy,?_⟩
  have eq := fp2_bytes_agree n m (base := l.addr (.u 1)) (v.area (.u 1)) same
  unfold Layout.ready
  rw [eq]
  exact h.ready 1

theorem First.second (v : l.Valid) (h : First l m a) (r : l.swu 1 m n code)
    (hit : simpleSwu (l.param 1) = .ok b) : code = 0#64 ∧ Both l n a b := by
  obtain ⟨zero,xy⟩ := r.1.ok h.ready hit
  have same := r.2.same (b := .xy 0) v (v.ordered (by change 448+192 ≤ 640; decide))
  exact ⟨zero,⟨h.hit,hit⟩,h.xy.preserve (v.area (.xy 0)) same,xy⟩

theorem Both.map (v : l.Valid) (h : Both l m a b) (r : l.iso 0 m n) : OneImage l n a b := by
  have same := r.2.same (b := .xy 1) v (v.ordered (by change 640+192 ≤ 832; decide))
  exact ⟨h.toRoots,h.left.mapped r.1,h.right.preserve (v.area (.xy 1)) same⟩

theorem OneImage.map (v : l.Valid) (h : OneImage l m a b) (r : l.iso 1 m n) : Images l n a b := by
  have same := r.2.same (b := .q 0) v (v.ordered (by change 832+288 ≤ 1120; decide))
  exact ⟨h.toRoots,h.left.preserve (v.area (.q 0)) same,h.right.mapped r.1⟩

theorem Images.add (h : Images l m a b) (r : l.added m n) : Added l n a b :=
  ⟨h.toRoots,h.left.add h.right r⟩

theorem Added.canonical (h : Added l m a b) :
    Canonical m (l.addr .sum) ∧ onCurve (decode (readPoint m (l.addr .sum))) := by
  rw [h.value.decode_eq]
  exact ⟨h.value.canonical,sum_curve h.first h.second⟩

theorem Added.clear (h : Added l m a b) (r : l.cleared m n) : Answer l n 0#64 := by
  unfold Layout.cleared at r
  rw [h.value.decode_eq] at r
  exact Answer.success h.first h.second r

#print axioms Fields.first
#print axioms First.second
#print axioms Both.map
#print axioms OneImage.map
#print axioms Images.add
#print axioms Added.canonical
#print axioms Added.clear

end Crypto.BlsHashToG2Point
