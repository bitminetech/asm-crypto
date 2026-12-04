import Reference.KzgBitReversal

namespace Crypto.KzgBitReversal

def first (bits : Nat) (i : Index bits) : Nat := min i.val (reversed bits i).val

@[simp] theorem first_reversed (bits : Nat) (i : Index bits) :
    first bits (reversed bits i) = first bits i := by
  simp [first, Nat.min_comm]

def PrefixCorrect {α : Type} {bits : Nat} (source current : Index bits → α) (processed : Nat) : Prop :=
  ∀ i, current i = if first bits i < processed then reference source i else source i

def swap {α : Type} {bits : Nat} (left right : Index bits) (buffer : Index bits → α) : Index bits → α :=
  fun i => if i = left then buffer right else if i = right then buffer left else buffer i

def visit {α : Type} {bits : Nat} (i : Index bits) (buffer : Index bits → α) : Index bits → α :=
  if i.val < (reversed bits i).val then swap i (reversed bits i) buffer else buffer

theorem prefix_empty {α : Type} {bits : Nat} (source : Index bits → α) :
    PrefixCorrect source source 0 := by
  intro i
  simp

private theorem first_eq_pair (bits : Nat) (i j : Index bits) (equal : first bits j = i.val) :
    j = i ∨ j = reversed bits i := by
  unfold first at equal
  rw [Nat.min_def] at equal
  split at equal
  · exact Or.inl (Fin.ext equal)
  · have eq : reversed bits j = i := Fin.ext equal
    exact Or.inr (by simpa using congrArg (reversed bits) eq)

private theorem fixed_pair_at_skipped_visit {bits : Nat} (i j : Index bits)
    (order : ¬i.val < (reversed bits i).val) (equal : first bits j = i.val) :
    reversed bits j = j := by
  have first_i : first bits i = i.val := by
    rcases first_eq_pair bits i j equal with rfl | rfl
    · exact equal
    · simpa using equal
  have fixed : reversed bits i = i := by
    apply Fin.ext
    unfold first at first_i
    rw [Nat.min_eq_right (by omega)] at first_i
    exact first_i
  rcases first_eq_pair bits i j equal with rfl | rfl
  · exact fixed
  · simpa using fixed.symm

private theorem prefix_at_other {α : Type} {bits : Nat} {source current : Index bits → α}
    {i j : Index bits} (correct : PrefixCorrect source current i.val)
    (notHere : first bits j ≠ i.val) :
    current j = if first bits j < i.val + 1 then reference source j else source j := by
  have unchanged : first bits j < i.val + 1 ↔ first bits j < i.val := by omega
  simpa only [unchanged] using correct j

theorem prefix_step {α : Type} {bits : Nat} {source current : Index bits → α}
    (i : Index bits) (correct : PrefixCorrect source current i.val) :
    PrefixCorrect source (visit i current) (i.val + 1) := by
  intro j
  unfold visit
  by_cases order : i.val < (reversed bits i).val
  · rw [if_pos order]
    have first_i : first bits i = i.val := Nat.min_eq_left (Nat.le_of_lt order)
    have first_r : first bits (reversed bits i) = i.val :=
      (first_reversed bits i).trans first_i
    have previous_i : current i = source i := by
      simpa only [first_i, Nat.lt_irrefl, if_false] using correct i
    have previous_r : current (reversed bits i) = source (reversed bits i) := by
      simpa only [first_r, Nat.lt_irrefl, if_false] using correct (reversed bits i)
    by_cases here : j = i
    · subst j
      simp [swap, first_i, reference, previous_r]
    · by_cases other : j = reversed bits i
      · subst j
        simp [swap, here, first_r, reference, previous_i]
      · have notHere : first bits j ≠ i.val := fun equal =>
          (first_eq_pair bits i j equal).elim here other
        simpa only [swap, here, other, if_false] using prefix_at_other correct notHere
  · rw [if_neg order]
    by_cases equal : first bits j = i.val
    · have fixed := fixed_pair_at_skipped_visit i j order equal
      have unchanged : current j = source j := by
        simpa only [equal, Nat.lt_irrefl, if_false] using correct j
      simp [equal, reference, fixed, unchanged]
    · exact prefix_at_other correct equal

def runPrefix {α : Type} {bits : Nat} (source : Index bits → α) : Nat → Index bits → α
  | 0 => source
  | i + 1 =>
    if inRange : i < 2 ^ bits then visit ⟨i, inRange⟩ (runPrefix source i) else runPrefix source i

theorem runPrefix_correct {α : Type} {bits : Nat} (source : Index bits → α) (processed : Nat)
    (bound : processed ≤ 2 ^ bits) : PrefixCorrect source (runPrefix source processed) processed := by
  induction processed with
  | zero => exact prefix_empty source
  | succ i ih =>
    have next : i < 2 ^ bits := by omega
    rw [runPrefix, dif_pos next]
    exact prefix_step ⟨i, next⟩ (ih (by omega))

theorem run_correct {α : Type} {bits : Nat} (source : Index bits → α) :
    runPrefix source (2 ^ bits) = reference source := by
  funext i
  have finished := runPrefix_correct source (2 ^ bits) (Nat.le_refl _) i
  have visited : first bits i < 2 ^ bits := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) i.isLt
  simpa only [if_pos visited] using finished

end Crypto.KzgBitReversal
