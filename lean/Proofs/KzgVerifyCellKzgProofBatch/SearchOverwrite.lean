import Proofs.KzgVerifyCellKzgProofBatch.SearchSlots

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.SearchSlots
open Crypto.Baseline (Address)
open Arm64 (Memory)

private theorem replace (m : Memory) (p : Address) (u v : BitVec 8) :
    (m.write8 p u).write8 p v = m.write8 p v := by
  simp only [Memory.write8,Memory.mk.injEq,Memory.rawPerm]
  funext a
  by_cases h : a = p
  · subst a
    simp only [if_true]
    cases e : m.cells p with
    | none => rfl
    | some pair => cases pair with
      | mk per v => cases per <;> rfl
  · simp [h]

private theorem commute (m : Memory) (p q : Address) (u v : BitVec 8) (ne : p ≠ q) :
    (m.write8 p u).write8 q v = (m.write8 q v).write8 p u := by
  simp only [Memory.write8,Memory.mk.injEq,Memory.rawPerm]
  funext a
  by_cases h : a = p
  · simp [h,ne]
  · simp [h,Ne.symm ne]

private theorem distinct (p a b : Address) (h : a ≠ b) : p + a ≠ p + b := by
  bv_omega

attribute [local irreducible] Memory.write8

private theorem overwrite (m : Memory) (p : Address) (u : BitVec 8) (v : Address) (i : Fin 8) :
    (m.write8 (p + BitVec.ofNat 64 i.val) u).write64 p v = m.write64 p v := by
  simp only [Memory.write64]
  match i with
  | ⟨0,_⟩ => rw [replace]
  | ⟨1,_⟩ => rw [commute _ _ (p + 0#64) u _ (distinct p 1#64 0#64 (by decide)),replace]
  | ⟨2,_⟩ => rw [commute _ _ (p + 0#64) u _ (distinct p 2#64 0#64 (by decide)),
      commute _ _ (p + 1#64) u _ (distinct p 2#64 1#64 (by decide)),replace]
  | ⟨3,_⟩ => rw [commute _ _ (p + 0#64) u _ (distinct p 3#64 0#64 (by decide)),
      commute _ _ (p + 1#64) u _ (distinct p 3#64 1#64 (by decide)),
      commute _ _ (p + 2#64) u _ (distinct p 3#64 2#64 (by decide)),replace]
  | ⟨4,_⟩ => rw [commute _ _ (p + 0#64) u _ (distinct p 4#64 0#64 (by decide)),
      commute _ _ (p + 1#64) u _ (distinct p 4#64 1#64 (by decide)),
      commute _ _ (p + 2#64) u _ (distinct p 4#64 2#64 (by decide)),
      commute _ _ (p + 3#64) u _ (distinct p 4#64 3#64 (by decide)),replace]
  | ⟨5,_⟩ => rw [commute _ _ (p + 0#64) u _ (distinct p 5#64 0#64 (by decide)),
      commute _ _ (p + 1#64) u _ (distinct p 5#64 1#64 (by decide)),
      commute _ _ (p + 2#64) u _ (distinct p 5#64 2#64 (by decide)),
      commute _ _ (p + 3#64) u _ (distinct p 5#64 3#64 (by decide)),
      commute _ _ (p + 4#64) u _ (distinct p 5#64 4#64 (by decide)),replace]
  | ⟨6,_⟩ => rw [commute _ _ (p + 0#64) u _ (distinct p 6#64 0#64 (by decide)),
      commute _ _ (p + 1#64) u _ (distinct p 6#64 1#64 (by decide)),
      commute _ _ (p + 2#64) u _ (distinct p 6#64 2#64 (by decide)),
      commute _ _ (p + 3#64) u _ (distinct p 6#64 3#64 (by decide)),
      commute _ _ (p + 4#64) u _ (distinct p 6#64 4#64 (by decide)),
      commute _ _ (p + 5#64) u _ (distinct p 6#64 5#64 (by decide)),replace]
  | ⟨7,_⟩ => rw [commute _ _ (p + 0#64) u _ (distinct p 7#64 0#64 (by decide)),
      commute _ _ (p + 1#64) u _ (distinct p 7#64 1#64 (by decide)),
      commute _ _ (p + 2#64) u _ (distinct p 7#64 2#64 (by decide)),
      commute _ _ (p + 3#64) u _ (distinct p 7#64 3#64 (by decide)),
      commute _ _ (p + 4#64) u _ (distinct p 7#64 4#64 (by decide)),
      commute _ _ (p + 5#64) u _ (distinct p 7#64 5#64 (by decide)),
      commute _ _ (p + 6#64) u _ (distinct p 7#64 6#64 (by decide)),replace]

theorem lastWrite (m : Memory) (p x y : Address) :
    (m.write64 p x).write64 p y = m.write64 p y := by
  conv => lhs; arg 1; simp only [Memory.write64]
  rw [show (Memory.write8 _ (p + 7#64) _).write64 p y = _ from overwrite _ p _ y 7,
    show (Memory.write8 _ (p + 6#64) _).write64 p y = _ from overwrite _ p _ y 6,
    show (Memory.write8 _ (p + 5#64) _).write64 p y = _ from overwrite _ p _ y 5,
    show (Memory.write8 _ (p + 4#64) _).write64 p y = _ from overwrite _ p _ y 4,
    show (Memory.write8 _ (p + 3#64) _).write64 p y = _ from overwrite _ p _ y 3,
    show (Memory.write8 _ (p + 2#64) _).write64 p y = _ from overwrite _ p _ y 2,
    show (Memory.write8 _ (p + 1#64) _).write64 p y = _ from overwrite _ p _ y 1,
    show (Memory.write8 _ (p + 0#64) _).write64 p y = _ from overwrite _ p _ y 0]

theorem step_step (m : Memory) (sp : Address) (j k : Nat) :
    step (step m sp j) sp k = step m sp k :=
  lastWrite _ _ _ _

#print axioms step_step
end Crypto.Kzg.VerifyCellKzgProofBatch.SearchSlots
