import EthLib.Cryptography.X25519
import Reference.X25519AddField

namespace Crypto.Reference

/-- The four little-endian words of a 32-byte field element. The representation
does not normalize the field element before or after a conditional swap. -/
abbrev X25519FieldWords := Fin 4 → BitVec 64

/-- Conditional swap in the Montgomery ladder, RFC 7748 section 5. -/
def x25519Cswap (swap : Bool) (left right : X25519FieldWords) :
    X25519FieldWords × X25519FieldWords :=
  if swap then (right, left) else (left, right)

namespace X25519Cswap

open EthLib.Cryptography.X25519 (Fp LadderState conditionalSwap)
open EthLib.Base.ByteOrder (ofLE toLE)

/-- Decode a full internal field representative. RFC 7748's wire decoder
clears bit 255 of a coordinate. The internal field layout uses all 256 bits. -/
def fieldValue (w : X25519FieldWords) : Fp :=
  Fin.ofNat EthLib.Cryptography.X25519.modulus
    (ofLE ((toLE 8 (w 0).toNat) ++ ((toLE 8 (w 1).toNat) ++
      ((toLE 8 (w 2).toNat) ++ (toLE 8 (w 3).toNat)))))

/-- Compose the two production leaf calls on the two disjoint ladder pairs. -/
theorem ladder_projection (swap pending : Bool)
    (x2 x3 z2 z3 : X25519FieldWords) :
    let x := x25519Cswap swap x2 x3
    let z := x25519Cswap swap z2 z3
    ⟨fieldValue x.1, fieldValue z.1, fieldValue x.2, fieldValue z.2, pending⟩ =
      conditionalSwap swap ⟨fieldValue x2, fieldValue z2, fieldValue x3, fieldValue z3, pending⟩ := by
  cases swap <;> rfl

/-- The leaf can update either pair. The other pair's coordinates are arbitrary. -/
structure ProjectsSwap (swap : Bool) (a b outA outB : X25519FieldWords) : Prop where
  xPair : ∀ (z2 z3 : Fp) (pending : Bool),
    let result := conditionalSwap swap ⟨fieldValue a, z2, fieldValue b, z3, pending⟩
    fieldValue outA = result.x2 ∧ fieldValue outB = result.x3
  zPair : ∀ (x2 x3 : Fp) (pending : Bool),
    let result := conditionalSwap swap ⟨x2, fieldValue a, x3, fieldValue b, pending⟩
    fieldValue outA = result.z2 ∧ fieldValue outB = result.z3

theorem projectsSwap (swap : Bool) (a b : X25519FieldWords) :
    ProjectsSwap swap a b (x25519Cswap swap a b).1 (x25519Cswap swap a b).2 := by
  cases swap <;> constructor <;> intros <;> exact ⟨rfl, rfl⟩

theorem projectsSwap_of_words (swap : Bool) (a b outA outB : X25519FieldWords)
    (left : ∀ i, outA i = (x25519Cswap swap a b).1 i)
    (right : ∀ i, outB i = (x25519Cswap swap a b).2 i) :
    ProjectsSwap swap a b outA outB := by
  rw [funext left, funext right]
  exact projectsSwap swap a b

end X25519Cswap
end Crypto.Reference
