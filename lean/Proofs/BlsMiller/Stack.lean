import Proofs.BlsMiller.Regions

set_option autoImplicit false
namespace Crypto.BlsMiller

open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def Layout.stack (l : Layout) (own : Nat) : Region := ⟨l.spill.base, l.spill.bytes + own⟩

/-- The private coefficient bank sits above the maximum child footprint.
    The residual space is kept for saved registers and alignment. -/
structure Geometry (l : Layout) (own : Nat) : Prop where
  start : l.work = l.spill.base + BitVec.ofNat 64 l.spill.bytes
  fits : (l.bank .work).bytes ≤ own
  positive : 0 < l.spill.bytes

/-- External bounds are given on entire buffers and the stack. The
    invocation does not assume separation of its internal temporaries. -/
structure Extents (l : Layout) (own : Nat) : Prop where
  stack : (l.stack own).Valid
  bank : ∀ b, b ≠ .work → (l.bank b).Valid
  scalar : l.scalar.Valid
  apart : ∀ a b, a ≠ .work → b ≠ .work → a ≠ b → (l.bank a).Disjoint (l.bank b)
  input : ∀ b, b ≠ .work → b ≠ .affine → l.scalar.Disjoint (l.bank b)
  stackBank : ∀ b, b ≠ .work → (l.stack own).Disjoint (l.bank b)
  stackP : (l.stack own).Disjoint l.scalar

variable {l : Layout} {own : Nat}

theorem Geometry.spill (_g : Geometry l own) :
    l.spill = slice (l.stack own) 0 l.spill.bytes := by
  simp [slice, Layout.stack]

theorem Geometry.work (g : Geometry l own) :
    l.bank .work = slice (l.stack own) l.spill.bytes (l.bank .work).bytes := by
  simp [slice, Layout.stack, Layout.bank, g.start]

private theorem work_positive (l : Layout) : 0 < (l.bank .work).bytes := by
  simp [Layout.bank]
  split <;> decide

theorem Geometry.spill_valid (g : Geometry l own) (e : Extents l own) : l.spill.Valid := by
  have h := slice_valid _ 0 l.spill.bytes e.stack (by simp [Layout.stack]) g.positive
  exact g.spill.symm ▸ h

theorem Geometry.work_valid (g : Geometry l own) (e : Extents l own) : (l.bank .work).Valid := by
  have h := slice_valid _ l.spill.bytes (l.bank .work).bytes e.stack
    (Nat.add_le_add_left g.fits _) (work_positive l)
  rw [← g.work] at h
  exact h

theorem Geometry.spill_inside (g : Geometry l own) (e : Extents l own) (p : Word) :
    l.spill.Contains p → (l.stack own).Contains p := by
  have h := slice_inside _ 0 l.spill.bytes e.stack (by simp [Layout.stack]) g.positive p
  rw [← g.spill] at h
  exact h

theorem Geometry.work_inside (g : Geometry l own) (e : Extents l own) (p : Word) :
    (l.bank .work).Contains p → (l.stack own).Contains p := by
  have h := slice_inside _ l.spill.bytes (l.bank .work).bytes e.stack
    (Nat.add_le_add_left g.fits _) (work_positive l) p
  rw [← g.work] at h
  exact h

theorem Geometry.spill_work (g : Geometry l own) (e : Extents l own) :
    l.spill.Disjoint (l.bank .work) := by
  have sep := slices_disjoint _ 0 l.spill.bytes l.spill.bytes (l.bank .work).bytes e.stack
    (by simp) (Nat.add_le_add_left g.fits _) g.positive (work_positive l)
  rw [← g.spill, ← g.work] at sep
  exact sep

theorem Geometry.valid (g : Geometry l own) (e : Extents l own) : l.Valid := by
  refine ⟨?_, ?_, ?_, e.scalar, ?_, ?_⟩
  · intro b
    by_cases eq : b = .work
    · subst b; exact g.work_valid e
    · exact e.bank _ eq
  · intro a b ne p hit
    by_cases ha : a = .work
    · subst a
      exact e.stackBank _ (Ne.symm ne) p ⟨g.work_inside e p hit.1, hit.2⟩
    by_cases hb : b = .work
    · subst b
      exact e.stackBank _ ne p ⟨g.work_inside e p hit.2, hit.1⟩
    exact e.apart _ _ ha hb ne p hit
  · intro b
    by_cases eq : b = .work
    · subst b; exact g.spill_work e
    · intro p hit
      exact e.stackBank _ eq p ⟨g.spill_inside e p hit.1, hit.2⟩
  · intro p hit
    exact e.stackP p ⟨g.spill_inside e p hit.1, hit.2⟩
  · intro b ne
    by_cases eq : b = .work
    · subst b
      intro p hit
      exact e.stackP p ⟨g.work_inside e p hit.2, hit.1⟩
    · exact e.input _ eq ne

#print axioms Geometry.spill
#print axioms Geometry.work
#print axioms Geometry.spill_valid
#print axioms Geometry.work_valid
#print axioms Geometry.spill_inside
#print axioms Geometry.work_inside
#print axioms Geometry.spill_work
#print axioms Geometry.valid

end Crypto.BlsMiller
