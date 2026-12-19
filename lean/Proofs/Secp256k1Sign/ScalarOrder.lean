import Proofs.Secp256k1Sign.ScalarState

namespace Crypto.Secp256k1.Sign

inductive ScalarOrder : Nat → List (Fin 9) → Prop where
  | done : ScalarOrder 9 []
  | next (j : Fin 9) {rest} (tail : ScalarOrder (j.val+1) rest) :
      ScalarOrder j.val (j :: rest)

theorem scalar_order : ScalarOrder 0 (List.finRange 9) := by
  exact .next 0 (.next 1 (.next 2 (.next 3 (.next 4 (.next 5 (.next 6 (.next 7 (.next 8 .done))))))))

theorem power_site {j : Fin 9} (h : (scalarAt j).right = none) : j = 6 :=
  Fin.ext ((scalar_layout j).2.2.2.2.mp h)

theorem scalar_update {m n t sp depth} (j : Fin 9)
    (first : BufferUpdate m n sp depth (scalarAt j).dst.offset 32)
    (rest : BufferUpdate n t sp depth 808 128) :
    BufferUpdate m t sp depth 808 128 := by
  have bounds := (scalar_inputs j).2.2.2
  refine ⟨first.space,by decide,?_⟩
  intro p bot top
  exact (rest.keep p bot top).trans (first.keep p bot (by omega))

end Crypto.Secp256k1.Sign
