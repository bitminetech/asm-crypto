import Reference.X25519SubStandard

namespace Crypto.X25519.Sub.Standard

open EthLib.Base.ByteOrder (ofLE toLE_ofLE)
open Crypto.Reference.Curve25519Sub (FieldElement modulus)

structure FieldResult (a b out : FieldElement) : Prop where
  exactRepresentative : ofLE out = representative a b
  bytes : out = reference a b
  representativeBound : ofLE out < 2 ^ 256
  field : fieldValue out = fieldValue a - fieldValue b

theorem FieldResult.of_exact (a b out : FieldElement)
    (exactResult : ofLE out = representative a b) : FieldResult a b out := by
  refine ⟨exactResult, ?_, EthLib.Base.ByteOrder.ofLE_lt out, ?_⟩
  · rw [reference, ← exactResult, toLE_ofLE]
  apply Fin.ext
  rw [Fin.val_sub]
  change ofLE out % modulus = ((modulus - ofLE b % modulus) + ofLE a % modulus) % modulus
  rw [exactResult, representative, (Crypto.Reference.Curve25519Sub.foldedDifference_reference a b).2,
    Nat.add_mod_mod]
  unfold Crypto.Reference.Curve25519Sub.differenceReference
  have hb := Nat.mod_lt (ofLE b) (by decide +kernel : 0 < modulus)
  congr 1
  omega

/-- Operand-independent timing weights depend on public modeled observations. -/
def traceCost {Event : Type} (weight : Event → Nat) (trace : List Event) : Nat :=
  (trace.map weight).sum

end Crypto.X25519.Sub.Standard
