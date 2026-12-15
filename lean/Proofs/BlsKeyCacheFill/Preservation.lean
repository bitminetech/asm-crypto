import Proofs.BlsKeyCacheFill.Ownership

namespace Crypto.BlsKeyCacheFill
open Crypto.BlsEthAggregatePubkeys (Stack)
open Crypto.Baseline (Region Address)

variable {f : Stack} {r : Request} {i : Nat} {initial m n u : Arm64.Memory}

def Intact (f : Stack) (m n : Arm64.Memory) := ∀ p, f.savedArea.Contains p → n.cells p = m.cells p

theorem Intact.trans (a : Intact f m n) (b : Intact f n u) : Intact f m u :=
  fun p hit => (b p hit).trans (a p hit)

theorem saved_inside (h : f.Good) : ∀ p, f.savedArea.Contains p → f.area.Contains p :=
  h.inside _ _ (by have := h.fits;unfold Stack.bytes;omega)

theorem callee_inside (h : f.Good) : ∀ p, f.callee.Contains p → f.area.Contains p :=
  h.inside 0 f.child (by unfold Stack.bytes;omega)

theorem callee_saved (h : f.Good) : f.callee.Disjoint f.savedArea :=
  h.separate _ _ _ _ (by have := h.fits;unfold Stack.bytes;omega) (by have := h.fits;unfold Stack.bytes;omega)

theorem callee_point (h : f.Good) : f.callee.Disjoint (⟨f.low,144⟩ : Region) := by
  rw [←f.accumulator_eq]
  exact h.separate _ _ _ _ (by omega) (by have := h.fits;unfold Stack.bytes;omega)

theorem point_valid (h : f.Good) : (⟨f.low,144⟩ : Region).Valid := by
  rw [←f.accumulator_eq]
  exact h.extent _ _ (by have := h.fits;unfold Stack.bytes;omega)

theorem Space.no_stack (room : Space r i f) :
    ∀ p, r.readable p ∨ r.writable p → ¬f.area.Contains p := by
  intro p hp
  rcases hp with h | ⟨j,hj,q⟩
  · exact room.apart.2 p h
  · exact fun hit => room.apart.1 p ⟨room.valid.slot_inside hj p q,hit⟩

theorem Space.protect (room : Space r i f) (h : Outside (r.slot i) m n) : Intact f m n :=
  fun p hit => h p (fun same => room.apart.1 p ⟨room.valid.slot_inside room.active p same,
    saved_inside room.good p hit⟩)

def Preserves (r : Request) (f : Stack) (m n : Arm64.Memory) :=
  ∀ p, ¬f.area.Contains p → ¬r.writable p → n.cells p = m.cells p

theorem Preserves.refl (r : Request) (f : Stack) (m : Arm64.Memory) : Preserves r f m m :=
  fun _ _ _ => rfl

theorem Preserves.trans (a : Preserves r f m n) (b : Preserves r f n u) : Preserves r f m u :=
  fun p sp slot => (b p sp slot).trans (a p sp slot)

theorem Outside.preserves (h : Outside f.area m n) (r : Request) : Preserves r f m n :=
  fun p sp _ => h p sp

theorem Space.preserves (room : Space r i f) (h : Outside (r.slot i) m n) : Preserves r f m n :=
  fun p _ slot => h p (fun hit => slot ⟨i,room.active,hit⟩)

theorem Space.child (room : Space r i f)
    (h : ∀ p, ¬f.callee.Contains p → ¬(⟨f.low,144⟩ : Region).Contains p → n.cells p = m.cells p) :
    Outside f.area m n ∧ Intact f m n := by
  constructor
  · exact fun p hp => h p (fun a => hp (callee_inside room.good p a)) (fun b => hp (room.good.acc_inside p b))
  · exact fun p hp => h p (fun a => callee_saved room.good p ⟨a,hp⟩) (fun b => room.good.acc_saved p ⟨b,hp⟩)

theorem Space.child_held (room : Space r i f)
    (h : ∀ p, (r.readable p ∨ r.writable p) ∨ f.savedArea.Contains p →
      ¬f.callee.Contains p → ¬(⟨f.low,144⟩ : Region).Contains p → n.cells p = m.cells p) :
    Held r m n ∧ Intact f m n := by
  constructor
  · intro p hp
    have away := room.no_stack p hp
    exact h p (.inl hp) (fun a => away (callee_inside room.good p a)) (fun b => away (room.good.acc_inside p b))
  · exact fun p hp => h p (.inr hp) (fun a => callee_saved room.good p ⟨a,hp⟩)
      (fun b => room.good.acc_saved p ⟨b,hp⟩)

end Crypto.BlsKeyCacheFill
