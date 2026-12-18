import Proofs.BlsMiller.Plan
import Proofs.BlsG2Double.Representation

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Crypto.BlsMiller

open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid slices_disjoint)

inductive Bank where
  | state | affine | line | work
  deriving DecidableEq

def Slot.bank : Slot → Bank
  | .x | .y | .z => .state
  | .qx | .qy => .affine
  | .c0 | .c2 | .c3 => .line
  | _ => .work

def Slot.index : Slot → Nat
  | .x | .qx | .c0 | .w0 => 0
  | .y | .qy | .c2 | .w1 => 1
  | .z | .c3 | .w2 => 2
  | .w3 => 3
  | .w4 => 4
  | .w5 => 5
  | .w6 => 6
  | .w7 => 7

structure Layout where
  addition : Bool
  t : Word
  q : Word
  p : Word
  line : Word
  work : Word
  spill : Region

def Layout.bank (l : Layout) : Bank → Region
  | .state => ⟨l.t, 288⟩
  | .affine => ⟨l.q, if l.addition then 192 else 0⟩
  | .line => ⟨l.line, 288⟩
  | .work => ⟨l.work, if l.addition then 672 else 768⟩

def Layout.scalar (l : Layout) : Region := ⟨l.p, 96⟩

def Layout.slot (l : Layout) (k : Slot) : Region := slice (l.bank k.bank) (96 * k.index) 96

def Layout.fits (l : Layout) (k : Slot) : Prop := 96 * k.index + 96 ≤ (l.bank k.bank).bytes

/-- The two read-only affine inputs may overlap. During doubling the
    second point argument is absent and has an empty extent. -/
structure Layout.Valid (l : Layout) : Prop where
  valid : ∀ b, (l.bank b).Valid
  disjoint : ∀ a b, a ≠ b → (l.bank a).Disjoint (l.bank b)
  spill : ∀ b, l.spill.Disjoint (l.bank b)
  scalar : l.scalar.Valid
  scalarSpill : l.spill.Disjoint l.scalar
  scalarBank : ∀ b, b ≠ .affine → l.scalar.Disjoint (l.bank b)

theorem Layout.slot_valid {l : Layout} (h : l.Valid) {k : Slot} (fit : l.fits k) :
    (l.slot k).Valid :=
  slice_valid _ _ _ (h.valid _) fit (by decide)

theorem Layout.inside {l : Layout} (h : l.Valid) {k : Slot} (fit : l.fits k) (p : Word) :
    (l.slot k).Contains p → (l.bank k.bank).Contains p :=
  slice_inside _ _ _ (h.valid _) fit (by decide) p

private theorem slot_unique (a b : Slot) :
    a.bank = b.bank → a.index = b.index → a = b := by
  cases a <;> cases b <;> decide +kernel

theorem Layout.separate {l : Layout} (h : l.Valid) {a b : Slot}
    (fa : l.fits a) (fb : l.fits b) (ne : a ≠ b) : (l.slot a).Disjoint (l.slot b) := by
  by_cases eq : a.bank = b.bank
  · have diff : a.index ≠ b.index := fun he => ne (slot_unique a b eq he)
    unfold Layout.slot
    unfold Layout.fits at fa fb
    rw [eq] at fa ⊢
    by_cases lt : a.index < b.index
    · exact slices_disjoint _ _ _ _ _ (h.valid _) (by omega) fb (by decide) (by decide)
    · intro p hit
      exact slices_disjoint _ (96 * b.index) 96 (96 * a.index) 96 (h.valid b.bank)
        (by omega) fa (by decide) (by decide) p ⟨hit.2, hit.1⟩
  · intro p hit
    exact h.disjoint _ _ eq p ⟨Layout.inside h fa p hit.1, Layout.inside h fb p hit.2⟩

theorem Layout.spill_separate {l : Layout} (h : l.Valid) {k : Slot} (fit : l.fits k) :
    l.spill.Disjoint (l.slot k) := by
  intro p hit
  exact h.spill _ p ⟨hit.1, Layout.inside h fit p hit.2⟩

theorem Layout.scalar_separate {l : Layout} (h : l.Valid) {k : Slot}
    (fit : l.fits k) (dest : k.bank ≠ .affine) : l.scalar.Disjoint (l.slot k) := by
  intro p hit
  exact h.scalarBank _ dest p ⟨hit.1, Layout.inside h fit p hit.2⟩

#print axioms Layout.slot_valid
#print axioms Layout.inside
#print axioms Layout.separate
#print axioms Layout.spill_separate
#print axioms Layout.scalar_separate

end Crypto.BlsMiller
