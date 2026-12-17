import Proofs.KzgG1Lincomb.Protect
import Proofs.KzgComputeKzgProof.Layout
import Proofs.KzgComputeCells.Ownership

set_option autoImplicit false
namespace Crypto.Kzg.ComputeKzgProof

open Crypto.Baseline (Address Region BorrowScope CallAccess AccessEvent)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice_inside regionSlices_disjoint)

def ownership (b : Buffers) (stack : Region) (fixed : Region → Prop) : BorrowScope where
  shared p := b.input.Contains p ∨ b.setup.Contains p ∨ b.encoded.Contains p ∨ ∃ r, fixed r ∧ r.Contains p
  exclusive p := stack.Contains p ∨ b.scratch.Contains p ∨ b.output.Contains p ∨ b.answer.Contains p

structure Allocation (b : Buffers) (stack : Region) (fixed : Region → Prop) : Prop extends b.Valid where
  stackSetup : stack.Disjoint b.setup
  stackValid : stack.Valid
  stackInput : stack.Disjoint b.input
  stackStorage : stack.Disjoint b.scratch
  stackEncoded : stack.Disjoint b.encoded
  stackAnswer : stack.Disjoint b.answer
  stackOutput : stack.Disjoint b.output
  constantsValid : ∀ r, fixed r → r.Valid
  constantsApart : ∀ r, fixed r → ∀ p, (ownership b stack fixed).exclusive p → ¬r.Contains p

variable {b : Buffers} {stack : Region} {fixed : Region → Prop}

theorem Allocation.apart (h : Allocation b stack fixed) (p : Address) :
    (ownership b stack fixed).shared p → ¬(ownership b stack fixed).exclusive p := by
  rintro (input | setup | encoded | ⟨r,member,hit⟩) owned
  · rcases owned with st | work | out | y
    · exact h.stackInput p ⟨st,input⟩
    · exact h.inputScratch p ⟨input,work⟩
    · exact h.inputOutput p ⟨input,out⟩
    · exact h.inputAnswer p ⟨input,y⟩
  · rcases owned with st | work | out | y
    · exact h.stackSetup p ⟨st,setup⟩
    · exact h.setupScratch p ⟨setup,work⟩
    · exact h.setupOutput p ⟨setup,out⟩
    · exact h.setupAnswer p ⟨setup,y⟩
  · rcases owned with st | work | out | y
    · exact h.stackEncoded p ⟨st,encoded⟩
    · exact h.encodedScratch p ⟨encoded,work⟩
    · exact h.encodedOutput p ⟨encoded,out⟩
    · exact h.encodedAnswer p ⟨encoded,y⟩
  · exact h.constantsApart r member p owned hit

export Crypto.Kzg.ComputeCells (stack_child stack_separate child_stack Delegated)

end Crypto.Kzg.ComputeKzgProof
