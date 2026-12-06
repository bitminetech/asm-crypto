import Reference.SHA512Block

namespace Crypto.SHA512OneShot

theorem drop_block_cons {α : Type} (blocks : List α) (i : Fin blocks.length) :
    blocks.drop i.val = blocks.get i :: blocks.drop (i.val + 1) := by
  obtain ⟨k, fits⟩ := i
  induction blocks generalizing k with
  | nil => cases fits
  | cons first rest ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at fits
      simpa only [List.drop_succ_cons, List.get_eq_getElem, List.getElem_cons_succ] using
        ih k (by omega)

end Crypto.SHA512OneShot
