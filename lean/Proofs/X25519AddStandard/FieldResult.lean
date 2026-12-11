import Reference.X25519AddStandard

namespace Crypto.X25519.Add.Standard

open EthLib.Base.ByteOrder (ofLE)

def representative (a b : FieldElement) : Nat :=
  foldCarry (foldCarry (ofLE a + ofLE b))

structure FieldResult (a b out : FieldElement) : Prop where
  exactRepresentative : ofLE out = representative a b
  representativeBound : ofLE out < 2 ^ 256
  field : fieldValue out = fieldValue a + fieldValue b

theorem FieldResult.of_exact (a b out : FieldElement)
    (exactResult : ofLE out = representative a b) : FieldResult a b out := by
  refine ⟨exactResult, EthLib.Base.ByteOrder.ofLE_lt out, fieldAddition a b out ?_⟩
  change ofLE out % modulus = sumReference a b
  rw [exactResult]
  exact (folded_sum_reference a b).2

/-- Operand-independent timing weights may depend on the public instruction
    and address observation in the model. -/
def traceCost {Event : Type} (weight : Event → Nat) (trace : List Event) : Nat :=
  (trace.map weight).sum

end Crypto.X25519.Add.Standard
