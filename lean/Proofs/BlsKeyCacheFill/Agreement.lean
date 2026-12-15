import Reference.BlsKeyCacheFill

namespace Crypto.BlsKeyCacheFill

open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsG1Neg (Point)
open EthLib.Cryptography.Bls (G1)
open Crypto.BlsG1Uncompress (encodePoint)

variable {key : FieldElement} {old : Entry}

theorem checked_key (key : FieldElement) (old : Entry) : (checked key old).key = key := by
  unfold checked
  cases BlsKeyValidatePoint.reference key <;> rfl

theorem checked_hit (key : FieldElement) (old : Entry) : (checked key old).hit key := by
  refine ⟨?_,checked_key key old⟩
  unfold checked
  cases BlsKeyValidatePoint.reference key <;> simp

theorem checked_valid (key : FieldElement) (old : Entry) : (checked key old).Valid := by
  right
  rw [checked_key]
  unfold checked
  cases BlsKeyValidatePoint.reference key <;> rfl

theorem fill_checked (valid : old.Valid) : fill key old = checked key old := by
  unfold fill
  split
  · rename_i h
    rcases valid with e | e
    · exact False.elim (h.1 e)
    · exact h.2 ▸ e
  · rfl

theorem fill_valid (key : FieldElement) (valid : old.Valid) : (fill key old).Valid := by
  rw [fill_checked valid]
  exact checked_valid key old

theorem fill_idempotent (key : FieldElement) (old : Entry) :
    fill key (fill key old) = fill key old := by
  have hit : (fill key old).hit key := by
    unfold fill
    split
    · assumption
    · exact checked_hit key old
  exact if_pos hit

theorem ethlib_success (valid : old.Valid) {p} (ok : G1.keyValidatePoint key = .ok p) :
    fill key old = ⟨1,key,(encodePoint p).x,(encodePoint p).y⟩ := by
  rw [fill_checked valid,checked,BlsKeyValidatePoint.reference,ok]
  rfl

theorem ethlib_reject (valid : old.Valid) {e} (bad : G1.keyValidatePoint key = .error e) :
    fill key old = ⟨2,key,old.x,old.y⟩ := by
  rw [fill_checked valid,checked,BlsKeyValidatePoint.reference,bad]
  rfl

theorem overflow_limit {first count capacity : Nat} (cap : capacity < 2^64)
    (overflow : 2^64 ≤ first + count) : limit first count capacity = capacity :=
  Nat.min_eq_right (by omega)

theorem unchanged {keys first count capacity cache i}
    (outside : i < first ∨ capacity ≤ i ∨ first + count ≤ i) :
    reference keys first count capacity cache i = cache i := by
  unfold reference limit
  exact if_neg (by omega)

theorem reference_valid {keys first count capacity cache i} (valid : (cache i : Entry).Valid) :
    (reference keys first count capacity cache i).Valid := by
  unfold reference
  split
  · exact fill_valid _ valid
  · exact valid

end Crypto.BlsKeyCacheFill
