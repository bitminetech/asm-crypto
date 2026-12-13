import Proofs.BlsG2Affine.Arithmetic
import Proofs.BlsG2Affine.CallSites

namespace Crypto.BlsG2Affine

open Crypto.BlsG2Neg (Point ValidCoordinate)
open Crypto.BlsFp6Mul (product)
open Crypto.BlsFp6MulV (representative)
open EthLib.Base.ByteOrder (ofLE toLE)

def invert (a : Coordinate) : Coordinate :=
  Crypto.BlsFp2Inverse.reference ⟨toLE 48 a.1, toLE 48 a.2⟩

set_option exponentiation.threshold 384 in
private theorem roundtrip {n : Nat} (valid : n < Crypto.BlsFpNeg.modulus) : ofLE (toLE 48 n) = n := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt (Nat.lt_trans valid (by decide))

theorem invert_representative (a : Crypto.BlsFp2Add.Element) (valid : ValidCoordinate a) :
    invert (representative a) = Crypto.BlsFp2Inverse.reference a := by
  unfold invert representative Crypto.BlsFp2Inverse.reference
  rw [roundtrip valid.1, roundtrip valid.2]

def Operation.evaluate (read : Operand → Coordinate) : Operation → Coordinate
  | .inverse input => invert (read input)
  | .square input => product (read input) (read input)
  | .multiply left right => product (read left) (read right)

structure Step (read : S → Operand → Coordinate) (site : Site) (before after : S) : Prop where
  value : read after site.output = site.operation.evaluate (read before)
  scratch : read after site.destination = site.operation.evaluate (read before)
  keeps : ∀ operand, operand ≠ site.output → operand ≠ site.destination →
    read after operand = read before operand

inductive Flow (read : S → Operand → Coordinate) : List Site → S → S → Prop where
  | nil (state : S) : Flow read [] state state
  | cons {site sites before middle after} :
      Step read site before middle → Flow read sites middle after → Flow read (site :: sites) before after

theorem flow_result {S : Type} {read : S → Operand → Coordinate} {before after : S} {p : Point}
    (trace : Flow read calls before after)
    (x : read before (.input 0) = representative p.x)
    (y : read before (.input 1) = representative p.y)
    (z : read before (.input 2) = representative p.z)
    (valid : Crypto.BlsG2Neg.Valid p) :
    (read after (.output 0), read after (.output 1)) = reference p := by
  change Flow read [_, _, _, _, _] before after at trace
  cases trace with
  | cons i remaining =>
    cases remaining with
    | cons s remaining =>
      cases remaining with
      | cons cube remaining =>
        cases remaining with
        | cons xOut remaining =>
          cases remaining with
          | cons yOut rest =>
            cases rest
            rw [← plan_eq_reference p valid]
            have inverse := i.value
            simp only [Operation.evaluate] at inverse
            rw [z, invert_representative p.z valid.2.2] at inverse
            have square := s.value
            simp only [Operation.evaluate, inverse] at square
            have cubic := cube.value
            simp only [Operation.evaluate] at cubic
            rw [square, s.keeps (.temporary 0) (by decide) (by decide), inverse] at cubic
            have resultX := xOut.value
            simp only [Operation.evaluate] at resultX
            rw [cube.keeps (.input 0) (by decide) (by decide), s.keeps (.input 0) (by decide) (by decide),
              i.keeps (.input 0) (by decide) (by decide), x, cube.keeps (.temporary 1) (by decide) (by decide), square] at resultX
            have resultY := yOut.value
            simp only [Operation.evaluate] at resultY
            rw [xOut.keeps (.input 1) (by decide) (by decide), cube.keeps (.input 1) (by decide) (by decide),
              s.keeps (.input 1) (by decide) (by decide), i.keeps (.input 1) (by decide) (by decide), y,
              xOut.keeps (.temporary 2) (by decide) (by decide), cubic] at resultY
            rw [yOut.keeps (.output 0) (by decide) (by decide), resultX, resultY]
            rfl

def coordinatePoint (a : Crypto.BlsFp6Neg.Element) : Point :=
  ⟨a.c0, a.c1, a.c2⟩

theorem flow_result_coordinates {S : Type} {read : S → Operand → Coordinate} {before after : S}
    (trace : Flow read calls before after) (a : Crypto.BlsFp6Neg.Element)
    (input : ∀ i, read before (.input i) = Crypto.BlsFp6Mul.coefficients a i)
    (valid : ∀ i, Crypto.BlsFp6Mul.reduced (Crypto.BlsFp6Mul.coefficients a i)) :
    (read after (.output 0), read after (.output 1)) = reference (coordinatePoint a) :=
  flow_result (p := coordinatePoint a) trace (input 0) (input 1) (input 2) ⟨valid 0, valid 1, valid 2⟩

end Crypto.BlsG2Affine
