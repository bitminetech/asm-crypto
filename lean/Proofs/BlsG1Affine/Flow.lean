import Proofs.BlsG1Affine.Arithmetic
import Proofs.BlsG1Affine.CallSites

namespace Crypto.BlsG1Affine

open Crypto.BlsG1Neg (Point)
open EthLib.Base.ByteOrder (ofLE)

def Operation.evaluate (read : Operand → Nat) : Operation → Nat
  | .inverse input => BlsG1Affine.inverse (read input)
  | .multiply left right => BlsG1Affine.multiply (read left) (read right)

structure Step (read : S → Operand → Nat) (site : Site) (before after : S) : Prop where
  value : read after site.output = site.operation.evaluate (read before)
  keeps : ∀ operand, operand ≠ site.output → read after operand = read before operand

inductive Flow (read : S → Operand → Nat) : List Site → S → S → Prop where
  | nil (state : S) : Flow read [] state state
  | cons {site sites before middle after} :
      Step read site before middle → Flow read sites middle after → Flow read (site :: sites) before after

theorem flow_result {S : Type} {read : S → Operand → Nat} {before after : S} {p : Point}
    (trace : Flow read calls before after)
    (x : read before (.input 0) = ofLE p.x)
    (y : read before (.input 1) = ofLE p.y)
    (z : read before (.input 2) = ofLE p.z)
    (valid : Crypto.BlsG1Neg.Valid p) :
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
            rw [z] at inverse
            have square := s.value
            simp only [Operation.evaluate, inverse] at square
            have cubic := cube.value
            simp only [Operation.evaluate] at cubic
            rw [square, s.keeps (.temporary 0) (by decide), inverse] at cubic
            have resultX := xOut.value
            simp only [Operation.evaluate] at resultX
            rw [cube.keeps (.input 0) (by decide), s.keeps (.input 0) (by decide),
              i.keeps (.input 0) (by decide), x, cube.keeps (.temporary 1) (by decide), square] at resultX
            have resultY := yOut.value
            simp only [Operation.evaluate] at resultY
            rw [xOut.keeps (.input 1) (by decide), cube.keeps (.input 1) (by decide),
              s.keeps (.input 1) (by decide), i.keeps (.input 1) (by decide), y,
              xOut.keeps (.temporary 2) (by decide), cubic] at resultY
            rw [yOut.keeps (.output 0) (by decide), resultX, resultY]
            rfl

end Crypto.BlsG1Affine
