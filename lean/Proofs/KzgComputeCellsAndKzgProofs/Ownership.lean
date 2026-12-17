import Proofs.KzgComputeCells.Ownership
import Proofs.KzgComputeCellsAndKzgProofs.Layout

set_option autoImplicit false
namespace Crypto.Kzg.ComputeCellsAndKzgProofs

open Crypto.Baseline (Address Region BorrowScope CallAccess AccessEvent)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice_inside regionSlices_disjoint)

def ownership (b : Buffers) (stack : Region) (fixed : Region → Prop) : BorrowScope where
  shared p := b.input.Contains p ∨ b.setup.Contains p ∨ ∃ r, fixed r ∧ r.Contains p
  exclusive p := stack.Contains p ∨ b.scratch.Contains p ∨ b.output.Contains p ∨ b.out.Contains p

structure Allocation (b : Buffers) (stack : Region) (fixed : Region → Prop) : Prop extends b.Valid where
  cellsAlignment : b.cells.toNat % 8 = 0
  stackValid : stack.Valid
  stackInput : stack.Disjoint b.input
  stackStorage : stack.Disjoint b.scratch
  stackSettings : stack.Disjoint b.setup
  stackProof : stack.Disjoint b.out
  stackOutput : stack.Disjoint b.output
  constantsValid : ∀ r, fixed r → r.Valid
  constantsApart : ∀ r, fixed r → ∀ p, (ownership b stack fixed).exclusive p → ¬r.Contains p

variable {b : Buffers} {stack : Region} {fixed : Region → Prop}

theorem Allocation.apart (h : Allocation b stack fixed) (p : Address) :
    (ownership b stack fixed).shared p → ¬(ownership b stack fixed).exclusive p := by
  rintro (input | setup | ⟨r,member,hit⟩) owned
  · rcases owned with st | work | out | proof
    · exact h.stackInput p ⟨st,input⟩
    · exact h.inputScratch p ⟨input,work⟩
    · exact h.inputOutput p ⟨input,out⟩
    · exact h.inputProof p ⟨input,proof⟩
  · rcases owned with st | work | out | proof
    · exact h.stackSettings p ⟨st,setup⟩
    · exact h.setupScratch p ⟨setup,work⟩
    · exact h.setupOutput p ⟨setup,out⟩
    · exact h.setupProof p ⟨setup,proof⟩
  · exact h.constantsApart r member p owned hit

theorem delegate_fk (ready : b.Ready) {f : BatchInverse.Stack} {rom : Region → Prop}
    (inside : ∀ p, f.area.Contains p → stack.Contains p)
    (code : ∀ r, rom r → fixed r) :
    ComputeCells.Delegated (ownership b stack fixed)
      ⟨fun p => b.fk.shared p ∨ ∃ r, rom r ∧ r.Contains p,
       fun p => b.fk.writable p ∨ f.area.Contains p⟩ := by
  constructor
  · rintro p ((setup|poly)|⟨r,hr,hp⟩)
    · exact .inl (.inr (.inl setup))
    · exact .inr (.inr (.inl (ready.poly_inside p poly)))
    · exact .inl (.inr (.inr ⟨r,code r hr,hp⟩))
  · rintro p ((arena|cells|proof)|st)
    · exact .inr (.inl (ready.arena_inside p arena))
    · exact .inr (.inr (.inl cells))
    · exact .inr (.inr (.inr proof))
    · exact .inl (inside p st)

#print axioms delegate_fk
end Crypto.Kzg.ComputeCellsAndKzgProofs
