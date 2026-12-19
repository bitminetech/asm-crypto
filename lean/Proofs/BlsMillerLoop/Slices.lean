import Proofs.BlsMillerLoop.Walk
import Proofs.BlsMiller.Grants

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsMiller (Layout Bank)

def Within (inner outer : Region) := ∀ p, inner.Contains p → outer.Contains p

variable {a b c d : Region}

theorem Within.trans (x : Within a b) (y : Within b c) : Within a c := fun p h => y p (x p h)

theorem Within.disjoint (x : Within a b) (y : Within c d) (sep : b.Disjoint d) :
    a.Disjoint c := fun p h => sep p ⟨x p h.1,y p h.2⟩

theorem flip (sep : a.Disjoint b) : b.Disjoint a := fun p h => sep p ⟨h.2,h.1⟩

structure Frame (buf : Buffers) (stack : Region) : Prop where
  buffers : buf.Valid
  valid : stack.Valid
  entries : stack.Disjoint buf.entries
  output : stack.Disjoint buf.output
  scratch : stack.Disjoint buf.scratch

/-- Addresses supplied by the wrapper to the current double or add call.
    In the double call the affine region has length zero. -/
structure AtRow (buf : Buffers) (i : Nat) (l : Layout) : Prop where
  index : i < buf.count
  state : l.t = buf.row i + 288#64
  scalar : l.p = buf.row i + 192#64
  affine : l.addition = true → l.q = buf.row i
  line : l.line = buf.work

variable {buf : Buffers} {i : Nat} {l : Layout}

theorem AtRow.record (a : AtRow buf i l) (v : buf.Valid) :
    (BlsMillerLoop.record (buf.row i)).Valid := v.record_at a.index

theorem AtRow.row_in (a : AtRow buf i l) (v : buf.Valid) :
    Within (BlsMillerLoop.record (buf.row i)) buf.entries :=
  fun _ => row_inside v.entries a.index

theorem AtRow.target_eq (a : AtRow buf i l) : l.bank .state = target (buf.row i) := by
  simp only [Layout.bank,target,a.state]

theorem AtRow.line_eq (a : AtRow buf i l) : l.bank .line = source buf.work := by
  simp only [Layout.bank,source,a.line]

theorem AtRow.scalar_eq (a : AtRow buf i l) :
    l.scalar = slice (source (buf.row i)) 192 96 := by
  rw [Layout.scalar,a.scalar]
  rfl

theorem AtRow.scalar_in (a : AtRow buf i l) (v : buf.Valid) : Within l.scalar (source (buf.row i)) := by
  rw [a.scalar_eq]
  exact slice_inside _ _ _ (source_valid (a.record v)) (by change 192+96 ≤ 288;decide) (by decide)

theorem AtRow.affine_in (a : AtRow buf i l) : Within (l.bank .affine) (source (buf.row i)) := by
  intro p h
  cases k : l.addition with
  | true =>
    simp only [Layout.bank,k,if_true,a.affine k,Region.Contains] at h
    exact ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (by decide : 192 ≤ 288) _)⟩
  | false =>
    simp only [Layout.bank,k,Bool.false_eq_true,if_false,Region.Contains,Nat.add_zero] at h
    omega

theorem AtRow.state_in (a : AtRow buf i l) (v : buf.Valid) : Within (l.bank .state) buf.entries := by
  rw [a.target_eq]
  exact fun p h => a.row_in v p (target_inside (a.record v) h)

theorem AtRow.input_in (a : AtRow buf i l) (v : buf.Valid) :
    Within (source (buf.row i)) buf.entries := fun p h => a.row_in v p (source_inside h)

theorem AtRow.line_in (a : AtRow buf i l) : Within (l.bank .line) buf.scratch := by
  rw [a.line_eq]
  intro p hit
  exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 288 ≤ 1056) _)⟩

theorem AtRow.valid_scalar (a : AtRow buf i l) (v : buf.Valid) : l.scalar.Valid := by
  rw [a.scalar_eq]
  exact slice_valid _ _ _ (source_valid (a.record v)) (by change 192+96 ≤ 288;decide) (by decide)

theorem AtRow.valid_bank (a : AtRow buf i l) (v : buf.Valid) (k : Bank) (h : k ≠ .work) :
    (l.bank k).Valid := by
  cases k with
  | work => contradiction
  | line => rw [a.line_eq];exact v.line
  | state => rw [a.target_eq];exact target_valid (a.record v)
  | affine =>
    cases kind : l.addition with
    | true =>
      have sv : (buf.row i).toNat + 576 ≤ 2^64 := a.record v
      simp only [Layout.bank,kind,a.affine kind,if_true,Region.Valid]
      omega
    | false =>
      simp only [Layout.bank,kind,Bool.false_eq_true,if_false,Region.Valid,Nat.add_zero]
      exact Nat.le_of_lt l.q.isLt

#print axioms Within.trans
#print axioms Within.disjoint
#print axioms flip
#print axioms AtRow.record
#print axioms AtRow.row_in
#print axioms AtRow.target_eq
#print axioms AtRow.line_eq
#print axioms AtRow.scalar_eq
#print axioms AtRow.scalar_in
#print axioms AtRow.affine_in
#print axioms AtRow.state_in
#print axioms AtRow.input_in
#print axioms AtRow.line_in
#print axioms AtRow.valid_scalar
#print axioms AtRow.valid_bank

end Crypto.BlsMillerLoop
