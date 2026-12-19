import Proofs.BlsMillerLoop.Slices

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMiller (Layout Bank Geometry Extents Grants Space)

def written (b : Buffers) (stack : Region) (p : Word) : Prop :=
  b.output.Contains p ∨ b.scratch.Contains p ∨ stack.Contains p ∨
    ∃ i, i < b.count ∧ (target (b.row i)).Contains p

def borrowed (b : Buffers) (stack : Region) (p : Word) : Prop :=
  b.entries.Contains p ∨ b.output.Contains p ∨ b.scratch.Contains p ∨ stack.Contains p

structure Access (b : Buffers) (stack : Region) (read write : Word → Prop) : Prop where
  frame : Frame b stack
  reads : ∀ p, borrowed b stack p → read p
  writes : ∀ p, written b stack p → write p

variable {b : Buffers} {stack : Region} {l : Layout} {i own : Nat}

theorem written.borrow {p : Word} (h : written b stack p) (v : b.Valid) : borrowed b stack p := by
  rcases h with h|h|h|⟨j,hj,h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact .inl (row_inside v.entries hj (target_inside (v.record_at hj) h))

theorem AtRow.banks (a : AtRow b i l) (v : b.Valid) (x y : Bank)
    (hx : x ≠ .work) (hy : y ≠ .work) (ne : x ≠ y) : (l.bank x).Disjoint (l.bank y) := by
  have state := (a.state_in v).disjoint a.line_in v.entriesScratch
  have affine := (a.affine_in.trans (a.input_in v)).disjoint a.line_in v.entriesScratch
  have pair : (l.bank .affine).Disjoint (l.bank .state) := by
    rw [a.target_eq]
    exact fun p hit => apart (a.record v) p ⟨a.affine_in p hit.1,hit.2⟩
  cases x <;> cases y <;> first | contradiction | exact state | exact affine | exact pair | exact flip state | exact flip affine | exact flip pair

theorem AtRow.extents (a : AtRow b i l) (f : Frame b stack) (valid : (l.stack own).Valid)
    (inside : Within (l.stack own) stack) : Extents l own := by
  have v := f.buffers
  have scalar := (a.scalar_in v).trans (a.input_in v)
  refine ⟨valid,a.valid_bank v,a.valid_scalar v,a.banks v,?_,?_,inside.disjoint scalar f.entries⟩
  · intro k nw na
    cases k with
    | work | affine => contradiction
    | state =>
      rw [a.target_eq]
      exact fun p hit => apart (a.record v) p ⟨a.scalar_in v p hit.1,hit.2⟩
    | line => exact scalar.disjoint a.line_in v.entriesScratch
  · intro k nw
    cases k with
    | work => contradiction
    | state => exact inside.disjoint (a.state_in v) f.entries
    | affine => exact inside.disjoint (a.affine_in.trans (a.input_in v)) f.entries
    | line => exact inside.disjoint a.line_in f.scratch

theorem AtRow.owned (a : AtRow b i l) (inside : Within (l.stack own) stack)
    {p : Word} (hit : BlsMiller.owned l own p) : written b stack p := by
  rcases hit with h|h|h
  · rw [a.target_eq] at h
    exact .inr (.inr (.inr ⟨i,a.index,h⟩))
  · exact .inr (.inl (a.line_in p h))
  · exact .inr (.inr (.inl (inside p h)))

theorem AtRow.grants {read write : Word → Prop} (a : AtRow b i l) (access : Access b stack read write)
    (geo : Geometry l own) (valid : (l.stack own).Valid) (inside : Within (l.stack own) stack) :
    Grants l own read write := by
  have v := access.frame.buffers
  refine ⟨⟨geo,a.extents access.frame valid inside⟩,?_,fun p h => access.writes p (a.owned inside h)⟩
  intro p h
  apply access.reads
  rcases h with (h|h)|h|h
  · exact .inl (a.input_in v p (a.scalar_in v p h))
  · exact .inl (a.input_in v p (a.affine_in p h))
  · exact .inl (a.state_in v p h)
  · exact .inr (.inr (.inr (inside p h)))

theorem AtRow.frame {m n : Arm64.Memory} (a : AtRow b i l) (f : Frame b stack)
    (inside : Within (l.stack own) stack)
    (kept : ∀ p, ¬BlsMiller.owned l own p → n.cells p = m.cells p) :
    OutsideRow m n b.pairs b.count i ∧ Unchanged m n b.output := by
  constructor
  · intro p h no
    apply kept
    rintro (hit|hit|hit)
    · rw [a.target_eq] at hit;exact no hit
    · exact f.buffers.entriesScratch p ⟨h,a.line_in p hit⟩
    · exact f.entries p ⟨inside p hit,h⟩
  · intro p h
    apply kept
    rintro (hit|hit|hit)
    · exact f.buffers.outputEntries p ⟨h,a.state_in f.buffers p hit⟩
    · exact f.buffers.outputScratch p ⟨h,a.line_in p hit⟩
    · exact f.output p ⟨inside p hit,h⟩

#print axioms written.borrow
#print axioms AtRow.banks
#print axioms AtRow.extents
#print axioms AtRow.owned
#print axioms AtRow.grants
#print axioms AtRow.frame

end Crypto.BlsMillerLoop
