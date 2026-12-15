import Proofs.BlsKeyCacheFill.LoopFacts

namespace Crypto.BlsKeyCacheFill

open Crypto.BlsEthAggregatePubkeys (Stack)
open Crypto.Baseline (Region Address)

variable {r : Request} {f : Stack} {initial m n u : Arm64.Memory} {i : Nat}

/-- Restrict agreement to the inputs and the entries this invocation owns.
    Disjoint invocations are free to fill other ranges during the call. -/
def Held (r : Request) (m n : Arm64.Memory) :=
  ∀ p, r.readable p ∨ r.writable p → n.cells p = m.cells p

theorem Held.refl (r : Request) (m : Arm64.Memory) : Held r m m := fun _ _ => rfl

theorem Held.trans (a : Held r m n) (b : Held r n u) : Held r m u :=
  fun p h => (b p h).trans (a p h)

theorem Held.of_outside (a : Outside f.area m n) (v : r.Valid) (apart : Apart r f.area) :
    Held r m n := by
  intro p hp
  apply a p
  rcases hp with hp | ⟨j,hj,q⟩
  · exact apart.2 p hp
  · exact fun w => apart.1 p ⟨v.slot_inside hj p q,w⟩

theorem Held.key (h : Held r m n) (v : r.Valid) (hi : r.active i) :
    r.keyAt n i = r.keyAt m i :=
  v.key_eq hi (fun p hit => h p (.inl (.inr ⟨i,hi,hit⟩)))

theorem Held.entry (h : Held r m n) (v : r.Valid) (hi : r.active i) :
    r.entryAt n i = r.entryAt m i :=
  v.entry_eq hi (fun p hit => h p (.inr ⟨i,hi,hit⟩))

theorem Held.same_hit (h : Held r m n) (v : r.Valid) (hi : r.active i) :
    (r.entryAt n i).hit (r.keyAt n i) ↔ (r.entryAt m i).hit (r.keyAt m i) := by
  rw [h.entry v hi,h.key v hi]

theorem Cursor.held (c : Cursor r initial m i) (v : r.Valid) (h : Held r m n) : Cursor r initial n i := by
  refine ⟨c.start,fun p hp => (h p (.inl hp)).trans (c.reads p hp),?_,?_⟩
  · intro j hj lt
    rw [h.entry v hj,c.done j hj lt]
  · intro j hj ge p hit
    exact (h p (.inr ⟨j,hj,hit⟩)).trans (c.pending j hj ge p hit)

/-- Key bytes in an uninitialized entry and the point fields play no role
    in determining whether the validation call is reached. -/
structure SameInputs (r : Request) (m n : Arm64.Memory) : Prop where
  keys : ∀ j, r.active j → r.keyAt m j = r.keyAt n j
  tags : ∀ j, r.active j → (r.entryAt m j).status = (r.entryAt n j).status
  stored : ∀ j, r.active j → (r.entryAt m j).status ≠ 0#64 → (r.entryAt m j).key = (r.entryAt n j).key

theorem SameInputs.hit (a : SameInputs r m n) (hi : r.active i) :
    (r.entryAt m i).hit (r.keyAt m i) ↔ (r.entryAt n i).hit (r.keyAt n i) := by
  unfold Entry.hit
  rw [← a.tags i hi,← a.keys i hi]
  exact and_congr_right fun h => by rw [a.stored i hi h]

theorem SameInputs.current (a : SameInputs r m n) (v : r.Valid) (hi : r.active i)
    {x y : Arm64.Memory} (left : Cursor r m x i) (right : Cursor r n y i) :
    r.keyAt x i = r.keyAt y i ∧ x.read64 (r.slot i).base = y.read64 (r.slot i).base ∧
      ((r.entryAt x i).hit (r.keyAt x i) ↔ (r.entryAt y i).hit (r.keyAt y i)) := by
  rw [left.hit v hi,right.hit v hi,left.key_eq v hi,right.key_eq v hi,left.tag v hi,right.tag v hi]
  exact ⟨a.keys i hi,a.tags i hi,a.hit hi⟩

end Crypto.BlsKeyCacheFill
