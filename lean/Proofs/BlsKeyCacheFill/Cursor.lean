import Proofs.BlsKeyCacheFill.Memory
import Proofs.BlsKeyCacheFill.Comparison

namespace Crypto.BlsKeyCacheFill

open Crypto.Baseline (Address Region)

variable {r : Request} {initial m n : Arm64.Memory} {i : Nat} {stack : Region}

def Apart (r : Request) (stack : Region) : Prop :=
  r.cache.Disjoint stack ∧ ∀ p, r.readable p → ¬stack.Contains p

/-- A call owns only the selected entries. Inactive entries may be modified
    by disjoint concurrent calls, so the result only constrains protected bytes. -/
structure Cursor (r : Request) (initial m : Arm64.Memory) (i : Nat) : Prop where
  start : r.first ≤ i
  reads : ∀ p, r.readable p → m.cells p = initial.cells p
  done : ∀ j, r.active j → j < i →
    r.entryAt m j = fill (r.keyAt initial j) (r.entryAt initial j)
  pending : ∀ j, r.active j → i ≤ j → ∀ p, (r.slot j).Contains p → m.cells p = initial.cells p

theorem begin_cursor (v : r.Valid) (apart : Apart r stack)
    (frame : ∀ p, ¬stack.Contains p → m.cells p = initial.cells p) :
    Cursor r initial m r.first := by
  refine ⟨le_rfl,fun p h => frame p (apart.2 p h),?_,?_⟩
  · intro j hj lt
    exact False.elim (Nat.not_lt_of_ge hj.1 lt)
  · intro j hj _ p hit
    exact frame p (fun h => apart.1 p ⟨v.slot_inside hj p hit,h⟩)

theorem Cursor.read_eq (a : Cursor r initial m i) (v : r.Valid) :
    Request.read m r.args = Request.read initial r.args :=
  v.read_eq (fun p h => a.reads p (.inl h))

theorem Cursor.key_eq (a : Cursor r initial m i) (v : r.Valid) (hi : r.active i) :
    r.keyAt m i = r.keyAt initial i :=
  v.key_eq hi (fun p hit => a.reads p (.inr ⟨i,hi,hit⟩))

theorem Cursor.old_eq (a : Cursor r initial m i) (v : r.Valid) (hi : r.active i) :
    r.entryAt m i = r.entryAt initial i := v.entry_eq hi (a.pending i hi le_rfl)

structure Updated (r : Request) (stack : Region) (i : Nat) (before after : Arm64.Memory) : Prop where
  entry : r.entryAt after i = fill (r.keyAt before i) (r.entryAt before i)
  frame : ∀ p, ¬stack.Contains p → ¬(r.slot i).Contains p → after.cells p = before.cells p

theorem cached (hit : (r.entryAt m i).hit (r.keyAt m i)) : Updated r stack i m m :=
  ⟨(if_pos hit).symm,fun _ _ _ => rfl⟩

theorem Cursor.advance (a : Cursor r initial m i) (v : r.Valid) (apart : Apart r stack)
    (hi : r.active i) (step : Updated r stack i m n) : Cursor r initial n (i+1) := by
  have others (j : Nat) (hj : r.active j) (diff : j ≠ i) (p : Address) (hit : (r.slot j).Contains p) :
      n.cells p = m.cells p := by
    apply step.frame p (fun h => apart.1 p ⟨v.slot_inside hj p hit,h⟩)
    intro h
    rcases Nat.lt_or_gt_of_ne diff with lt | gt
    · exact v.separate hi lt p ⟨hit,h⟩
    · exact v.separate hj gt p ⟨h,hit⟩
  refine ⟨Nat.le_succ_of_le a.start,?_,?_,?_⟩
  · intro p hp
    exact (step.frame p (apart.2 p hp) (fun h => v.exclusive p ⟨i,hi,h⟩ hp)).trans (a.reads p hp)
  · intro j hj lt
    by_cases same : j = i
    · subst j
      rw [step.entry,a.key_eq v hi,a.old_eq v hi]
    · exact (v.entry_eq hj (others j hj same)).trans (a.done j hj (by omega))
  · intro j hj ge p hit
    exact (others j hj (by omega) p hit).trans (a.pending j hj (by omega) p hit)

theorem Cursor.finished (a : Cursor r initial m i) (exit : r.stop ≤ i) (j : Nat) (hj : r.active j) :
    r.entryAt m j = reference (r.keyAt initial) r.first r.count r.capacity (r.entryAt initial) j := by
  unfold Request.active Request.stop at hj
  rw [reference,if_pos hj]
  exact a.done j hj (lt_of_lt_of_le hj.2 exit)

theorem Cursor.protected (a : Cursor r initial m i) (v : r.Valid) (apart : Apart r stack)
    (frame : ∀ p, ¬stack.Contains p → n.cells p = m.cells p) : Cursor r initial n i := by
  have slots (j : Nat) (hj : r.active j) (p) (hit : (r.slot j).Contains p) :=
    frame p (fun h => apart.1 p ⟨v.slot_inside hj p hit,h⟩)
  exact ⟨a.start,fun p h => (frame p (apart.2 p h)).trans (a.reads p h),
    fun j hj lt => (v.entry_eq hj (slots j hj)).trans (a.done j hj lt),
    fun j hj ge p hit => (slots j hj p hit).trans (a.pending j hj ge p hit)⟩

end Crypto.BlsKeyCacheFill
