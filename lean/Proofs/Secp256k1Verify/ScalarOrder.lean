import Proofs.Secp256k1Verify.ScalarState

namespace Crypto.Secp256k1.Verify
open Sign (order R2 product_lt)

inductive ScalarOrder : Nat → List (Fin 8) → Prop where
  | done : ScalarOrder 8 []
  | next (j : Fin 8) {rest} (tail : ScalarOrder (j.val+1) rest) :
      ScalarOrder j.val (j :: rest)

theorem scalar_order : ScalarOrder 0 (List.finRange 8) := by
  exact .next 0 (.next 1 (.next 2 (.next 3 (.next 4 (.next 5 (.next 6 (.next 7 .done)))))))

theorem power_site {j : Fin 8} (h : (scalarAt j).right = none) : j = 1 :=
  Fin.ext ((scalar_layout j).2.mp h)

theorem scalar_update {m n t sp depth} (j : Fin 8)
    (first : BufferUpdate m n sp depth (scalarAt j).dst.offset 32)
    (rest : BufferUpdate n t sp depth 576 192) :
    BufferUpdate m t sp depth 576 192 := by
  have bounds := (scalar_inputs j).2.2.2
  refine ⟨first.space,by decide,?_⟩
  intro p bot top
  exact (rest.keep p bot top).trans (first.keep p bot (by omega))

end Crypto.Secp256k1.Verify
