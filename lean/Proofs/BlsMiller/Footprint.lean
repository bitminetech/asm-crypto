import Proofs.BlsMiller.Callees
import Proofs.BlsMiller.Stack

set_option autoImplicit false
set_option maxRecDepth 18000
namespace Crypto.BlsMiller

open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

/-- A child may use the top of the spill area below its incoming link.
    ARM64 and RISC-V pass the link in a register. -/
def below (l : Layout) (length gap : Nat) : Region :=
  ⟨l.work - BitVec.ofNat 64 gap - BitVec.ofNat 64 length, length⟩

structure Space (l : Layout) (own : Nat) : Prop extends Geometry l own, Extents l own

variable {l : Layout} {own length gap : Nat}

theorem Space.valid (a : Space l own) : l.Valid := a.toGeometry.valid a.toExtents

theorem Space.spill_ok (a : Space l own) : l.spill.Valid := a.toGeometry.spill_valid a.toExtents

theorem Space.work_nat (a : Space l own) :
    l.work.toNat = l.spill.base.toNat + l.spill.bytes := by
  have fits : l.spill.bytes < (l.stack own).bytes := by
    have bound := a.fits
    change _ < l.spill.bytes + own
    cases kind : l.addition <;> simp [Layout.bank,kind] at bound <;> omega
  rw [a.start]
  have h : l.spill.base.toNat + (l.stack own).bytes ≤ 2^64 := a.stack
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : l.spill.bytes < 2^64), Nat.mod_eq_of_lt (by omega)]

theorem Space.room (a : Space l own) (size : length ≤ l.spill.bytes) : length ≤ l.work.toNat := by
  rw [a.work_nat]
  omega

theorem Space.below_slice (a : Space l own) (fit : length + gap ≤ l.spill.bytes) :
    below l length gap = slice l.spill (l.spill.bytes - (length + gap)) length := by
  have split : BitVec.ofNat 64 l.spill.bytes =
      BitVec.ofNat 64 (l.spill.bytes - (length + gap)) +
      (BitVec.ofNat 64 length + BitVec.ofNat 64 gap) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.sub_add_cancel fit]
  unfold below slice
  rw [a.start, split]
  congr 1
  bv_omega

theorem Space.below_valid (a : Space l own) (fit : length + gap ≤ l.spill.bytes)
    (pos : 0 < length) : (below l length gap).Valid := by
  rw [a.below_slice fit]
  exact slice_valid _ _ _ a.spill_ok (by omega) pos

theorem Space.below_spill (a : Space l own) (fit : length + gap ≤ l.spill.bytes)
    (pos : 0 < length) (p : Word) : (below l length gap).Contains p → l.spill.Contains p := by
  rw [a.below_slice fit]
  exact slice_inside _ _ _ a.spill_ok (by omega) pos p

theorem Space.below_stack (a : Space l own) (fit : length + gap ≤ l.spill.bytes)
    (pos : 0 < length) (p : Word) (hit : (below l length gap).Contains p) :
    (l.stack own).Contains p :=
  a.toGeometry.spill_inside a.toExtents p (a.below_spill fit pos p hit)

theorem Space.below_slot (a : Space l own) (fit : length + gap ≤ l.spill.bytes)
    (pos : 0 < length) {k : Slot} (ok : l.fits k) :
    (below l length gap).Disjoint (l.slot k) :=
  fun p h => Layout.spill_separate a.valid ok p ⟨a.below_spill fit pos p h.1,h.2⟩

theorem scalar_inside (v : l.Valid) (y : Bool) (p : Word) :
    (scalarSlot l y).Contains p → l.scalar.Contains p :=
  slice_inside _ _ _ v.scalar (by cases y <;> simp [Layout.scalar]) (by decide) p

theorem Space.below_scalar (a : Space l own) (fit : length + gap ≤ l.spill.bytes)
    (pos : 0 < length) (y : Bool) : (below l length gap).Disjoint (scalarSlot l y) :=
  fun p h => a.valid.scalarSpill p ⟨a.below_spill fit pos p h.1,scalar_inside a.valid y p h.2⟩

theorem Space.below_link (a : Space l own) (fit : length + 8 ≤ l.spill.bytes)
    (pos : 0 < length) : (below l length 8).Disjoint (below l 8 0) := by
  rw [a.below_slice fit, a.below_slice (show 8 + 0 ≤ l.spill.bytes by omega)]
  exact slices_disjoint _ _ _ _ _ a.spill_ok (by omega) (by omega) pos (by decide)

/-- The complete set of memory locations writable by a wrapper or a child. -/
def owned (l : Layout) (own : Nat) (p : Word) :=
  (l.bank .state).Contains p ∨ (l.bank .line).Contains p ∨ (l.stack own).Contains p

def externalInput (l : Layout) (p : Word) :=
  l.scalar.Contains p ∨ (l.bank .affine).Contains p

def Fixed (l : Layout) (own : Nat) (r : Region) :=
  ∀ p, owned l own p → ¬r.Contains p

theorem Space.owned_bank (a : Space l own) {b : Bank} (w : b ≠ .affine) (p : Word)
    (hit : (l.bank b).Contains p) : owned l own p := by
  cases b with
  | state => exact .inl hit
  | line => exact .inr (.inl hit)
  | affine => contradiction
  | work => exact .inr (.inr (a.toGeometry.work_inside a.toExtents p hit))

theorem Space.owned_slot (a : Space l own) {k : Slot} (fit : l.fits k) (w : k.bank ≠ .affine)
    (p : Word) (hit : (l.slot k).Contains p) : owned l own p :=
  a.owned_bank w p (Layout.inside a.valid fit p hit)

theorem Space.output_fixed (a : Space l own) {k : Slot} (fit : l.fits k) (w : k.bank ≠ .affine)
    {r : Region} (fixed : Fixed l own r) : (l.slot k).Disjoint r :=
  fun p h => fixed p (a.owned_slot fit w p h.1) h.2

theorem Space.below_fixed (a : Space l own) (fit : length + gap ≤ l.spill.bytes)
    (pos : 0 < length) {r : Region} (fixed : Fixed l own r) : (below l length gap).Disjoint r :=
  fun p h => fixed p (.inr (.inr (a.below_stack fit pos p h.1))) h.2

theorem Space.input_separated (a : Space l own) (p : Word) (read : externalInput l p) :
    ¬owned l own p := by
  intro hit
  rcases read with x | x <;> rcases hit with t | o | stack
  · exact a.input .state (by decide) (by decide) p ⟨x,t⟩
  · exact a.input .line (by decide) (by decide) p ⟨x,o⟩
  · exact a.stackP p ⟨stack,x⟩
  · exact a.valid.disjoint .affine .state (by decide) p ⟨x,t⟩
  · exact a.valid.disjoint .affine .line (by decide) p ⟨x,o⟩
  · exact a.stackBank .affine (by decide) p ⟨stack,x⟩

#print axioms Space.valid
#print axioms Space.spill_ok
#print axioms Space.work_nat
#print axioms Space.room
#print axioms Space.below_slice
#print axioms Space.below_valid
#print axioms Space.below_spill
#print axioms Space.below_stack
#print axioms Space.below_slot
#print axioms scalar_inside
#print axioms Space.below_scalar
#print axioms Space.below_link
#print axioms Space.owned_bank
#print axioms Space.owned_slot
#print axioms Space.output_fixed
#print axioms Space.below_fixed
#print axioms Space.input_separated

end Crypto.BlsMiller
