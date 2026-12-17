import Proofs.KzgG1Lincomb.Protect
import Proofs.KzgBlobToKzgCommitment.Layout
import Proofs.KzgComputeCells.Ownership

set_option autoImplicit false
namespace Crypto.Kzg.BlobToKzgCommitment

open Crypto.Baseline (Address Region BorrowScope CallAccess AccessEvent)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice_inside regionSlices_disjoint)

def ownership (b : Buffers) (stack : Region) (fixed : Region → Prop) : BorrowScope where
  shared p := b.input.Contains p ∨ b.setup.Contains p ∨ ∃ r, fixed r ∧ r.Contains p
  exclusive p := stack.Contains p ∨ b.scratch.Contains p ∨ b.output.Contains p

structure Allocation (b : Buffers) (stack : Region) (fixed : Region → Prop) : Prop extends b.Valid where
  stackSetup : stack.Disjoint b.setup
  stackValid : stack.Valid
  stackInput : stack.Disjoint b.input
  stackStorage : stack.Disjoint b.scratch
  stackOutput : stack.Disjoint b.output
  constantsValid : ∀ r, fixed r → r.Valid
  constantsApart : ∀ r, fixed r → ∀ p, (ownership b stack fixed).exclusive p → ¬r.Contains p

variable {b : Buffers} {stack : Region} {fixed : Region → Prop}

theorem Allocation.apart (h : Allocation b stack fixed) (p : Address) :
    (ownership b stack fixed).shared p → ¬(ownership b stack fixed).exclusive p := by
  rintro (input | setup | ⟨r,member,hit⟩) owned
  · rcases owned with st | work | out
    · exact h.stackInput p ⟨st,input⟩
    · exact h.inputScratch p ⟨input,work⟩
    · exact h.inputOutput p ⟨input,out⟩
  · rcases owned with st | work | out
    · exact h.stackSetup p ⟨st,setup⟩
    · exact h.setupScratch p ⟨setup,work⟩
    · exact h.setupOutput p ⟨setup,out⟩
  · exact h.constantsApart r member p owned hit

open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Lincomb (FrameFit)

theorem Allocation.lincomb {f : Stack} (h : Allocation b stack fixed) (ready : b.Ready)
    (fit : FrameFit f) (align : f.low.toNat % 16 = 0)
    (sub : ∀ p, f.area.Contains p → stack.Contains p) :
    G1Lincomb.Enough b.combination f := by
  refine ⟨⟨ready.combination_valid,ready.combination_aligned,fit,align,?_⟩,
    by change G1Lincomb.required 4096 ≤ 168232; decide⟩
  intro p live frame
  rcases ready.combination_live p live with a|a
  · exact h.stackSetup p ⟨sub p frame,a⟩
  · exact h.stackStorage p ⟨sub p frame,a⟩

theorem Allocation.lincomb_fixed {f : Stack} (h : Allocation b stack fixed) (ready : b.Ready)
    (sub : ∀ p, f.area.Contains p → stack.Contains p) {a : Region} (ha : fixed a) :
    G1Lincomb.Immutable b.combination f a := by
  refine ⟨h.constantsValid a ha,?_,?_⟩
  · intro p hp
    exact h.constantsApart a ha p (.inl (sub p hp.1)) hp.2
  · intro p hp w
    exact h.constantsApart a ha p (.inr (.inl (ready.combination_writes p w))) hp

export Crypto.Kzg.ComputeCells (stack_child stack_separate child_stack Delegated)

end Crypto.Kzg.BlobToKzgCommitment
