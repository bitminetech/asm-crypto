-- Adapted proof from ethereum/EthLib@784bccaf1632af158cbe8fd7c056137cfd6c47b8.
module

public import EthLib.Cryptography.Bls.G1
public import EthLib.Cryptography.Bls.G2
public import EthLib.Cryptography.Proofs.Bls.BaseFieldMap

/-!
# Proofs: the BLS12-381 curves under a map of base fields

A map of base fields acts on each coordinate of a point of `G1` or `G2`.

The code of `G1` reads only the field operations, so a map that respects those is enough for it.

When it respects the operations of the base fields, it commutes with each curve operation.

So a computation on one base field gives the same point on the other, once mapped.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls

open EthLib.Cryptography.BaseField (Hom)

namespace G1

variable {F G : Type} [FieldOps F] [FieldOps G]

/-- A map of the field operations, applied to the three coordinates. -/
def map (f : FieldOps.Hom F G) (p : G1 F) : G1 G := ⟨f p.x, f p.y, f p.z⟩

@[simp] private theorem map_x (f : FieldOps.Hom F G) (p : G1 F) : (map f p).x = f p.x := rfl
@[simp] private theorem map_y (f : FieldOps.Hom F G) (p : G1 F) : (map f p).y = f p.y := rfl
@[simp] private theorem map_z (f : FieldOps.Hom F G) (p : G1 F) : (map f p).z = f p.z := rfl

/-- The map of a point given by its coordinates. -/
theorem map_mk (f : FieldOps.Hom F G) (x y z : F) : map f ⟨x, y, z⟩ = ⟨f x, f y, f z⟩ := rfl

theorem map_zero (f : FieldOps.Hom F G) : map f zero = zero := by
  simp only [map, zero, f.map_zero, f.map_one]

theorem map_isInfinity (f : FieldOps.Hom F G) (p : G1 F) :
    (map f p).isInfinity = p.isInfinity := by
  simp only [map, isInfinity, f.map_isZero]

theorem map_double (f : FieldOps.Hom F G) (p : G1 F) :
    map f p.double = (map f p).double := by
  unfold double map
  simp only [f.map_isZero]
  cases FieldOps.isZero p.z
  · simp only [Bool.false_eq_true, ↓reduceIte, f.map_add, f.map_sub, f.map_mul]
  · simp only [↓reduceIte]

theorem map_neg (f : FieldOps.Hom F G) (p : G1 F) : map f (-p) = -map f p := by
  show map f (neg p) = neg (map f p)
  simp only [map, neg, f.map_neg]

theorem map_addGeneral (f : FieldOps.Hom F G) (p q : G1 F) :
    map f (addGeneral p q) = addGeneral (map f p) (map f q) := by
  unfold addGeneral
  simp only [apply_ite (map f), map_double, map_zero, map_mk, map_x, map_y, map_z,
    ← f.map_mul, ← f.map_add, ← f.map_sub, f.map_beq]

theorem map_addMixed (f : FieldOps.Hom F G) (p q : G1 F) :
    map f (addMixed p q) = addMixed (map f p) (map f q) := by
  unfold addMixed
  simp only [apply_ite (map f), map_double, map_zero, map_mk, map_x, map_y, map_z,
    ← f.map_mul, ← f.map_add, ← f.map_sub, f.map_beq]

theorem map_add (f : FieldOps.Hom F G) (p q : G1 F) : map f (p + q) = map f p + map f q := by
  show map f (add p q) = add (map f p) (map f q)
  unfold add
  simp only [apply_ite (map f), map_addMixed, map_addGeneral, map_z, f.map_isZero,
    ← f.map_one, f.map_beq]

/-- A map of the field operations commutes with the sum, written as a function. -/
theorem map_add_fn (f : FieldOps.Hom F G) (p q : G1 F) :
    map f (add p q) = add (map f p) (map f q) :=
  map_add f p q

/-- A map of the field operations commutes with the negation, written as a function. -/
theorem map_neg_fn (f : FieldOps.Hom F G) (p : G1 F) : map f (neg p) = neg (map f p) :=
  map_neg f p

theorem map_toAffine (f : FieldOps.Hom F G) (p : G1 F) :
    Prod.map f f p.toAffine = (map f p).toAffine := by
  unfold toAffine
  simp only [map, f.map_isZero]
  split
  · simp only [Prod.map, f.map_zero]
  · simp only [Prod.map, f.map_mul, f.map_inverse]

theorem map_mulNat (f : FieldOps.Hom F G) (p : G1 F) (k : Nat) :
    map f (mulNat p k) = mulNat (map f p) k := by
  induction k using Nat.strongRecOn generalizing p with
  | _ k ih =>
    rw [mulNat.eq_1 p k, mulNat.eq_1 (map f p) k]
    split
    · exact map_zero f
    · have h := ih (k / 2) (by omega) p.double
      rw [map_double] at h
      dsimp only
      split
      · rw [← h]
        exact map_add f p _
      · exact h

theorem map_mul (f : FieldOps.Hom F G) (p : G1 F) (s : Fr) : map f (p.mul s) = (map f p).mul s :=
  map_mulNat f p s.val

/-- A map of the field operations keeps the projective equality of two points. -/
theorem map_projectiveEq (f : FieldOps.Hom F G) (p q : G1 F) :
    projectiveEq (map f p) (map f q) = projectiveEq p q := by
  simp only [projectiveEq, map, f.map_isZero, ← f.map_mul, f.map_beq]

/-! ### Double and add -/

/-- Unfolding equation for the scalar multiplication, in the shape that the proofs rewrite with. -/
theorem mulNat_def (p : G1 F) (k : Nat) :
    mulNat p k = if k = 0 then zero
      else if k % 2 = 1 then add p (mulNat (double p) (k / 2))
      else mulNat (double p) (k / 2) := by
  rw [mulNat]

end G1
end EthLib.Cryptography.Bls
