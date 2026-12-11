import Proofs.BlsG1InSubgroup.X86Scope

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Mul.Standard.X86_64 (callerOwned stackAndLink entryLink pointInput scalarInput pointOutput)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

set_option maxRecDepth 16000

structure ScalarPlacement (a : Authority) (child : Cpu) : Prop where
  stackValid : (stackAndLink child).Valid
  pointValid : (pointInput child).Valid
  scalarValid : (scalarInput child).Valid
  outputValid : (pointOutput child).Valid
  stackOutput : (callerOwned child).Disjoint (pointOutput child)
  stackPoint : (callerOwned child).Disjoint (pointInput child)
  stackScalar : (callerOwned child).Disjoint (scalarInput child)
  outputLink : (pointOutput child).Disjoint (entryLink child)
  outputPoint : (pointOutput child).Disjoint (pointInput child)
  outputScalar : (pointOutput child).Disjoint (scalarInput child)
  stackRead : ∀ p, (callerOwned child).Contains p → canonical p = true ∧ a.readable p
  stackWrite : ∀ p, (callerOwned child).Contains p → canonical p = true ∧ a.writable p
  linkRead : ∀ p, (entryLink child).Contains p → canonical p = true ∧ a.readable p
  pointRead : ∀ p, (pointInput child).Contains p → canonical p = true ∧ a.readable p
  scalarRead : ∀ p, (scalarInput child).Contains p → canonical p = true ∧ a.readable p
  outputWrite : ∀ p, (pointOutput child).Contains p → canonical p = true ∧ a.writable p

private theorem owned_window {s : Cpu} (valid : (fullStack s).Valid) {off size : Nat}
    (contained : off+size ≤ 2280) (positive : 0 < size) (p : Val)
    (inside : (slice (fullStack s) off size).Contains p) : (ownedStack s).Contains p := by
  have ok : (ownedStack s).Valid :=
    slice_valid _ _ _ valid (by change 2280 ≤ 2288; decide) (by decide)
  have eq : slice (ownedStack s) off size = slice (fullStack s) off size := by
    simp only [ownedStack,slice,BitVec.add_zero]
  exact slice_inside _ _ _ ok contained positive p (eq.symm ▸ inside)

theorem scalar_placement {adx again : Bool} {base : Val} (c : Invocation adx base)
    {s child : Cpu} (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64)
    (point : s.regs.get .rbx = c.cpu.regs.get .rdi)
    (loadedScalar : (scalarLiteralRegion base).Valid) (entry : ScalarEntry adx again base s child) :
    ScalarPlacement c.clipped child := by
  obtain ⟨owned, joined, link⟩ := scalar_stack (scalar_register_stack stack entry)
  have output : pointOutput child = if again then scalarSecond c.cpu else scalarFirst c.cpu :=
    scalar_register_output stack entry
  have input : pointInput child = if again then scalarFirst c.cpu else inputRegion c.cpu :=
    scalar_register_input stack entry point
  have scalar : scalarInput child = scalarLiteralRegion base := by
    unfold scalarInput scalarLiteralRegion
    rw [entry.literal]
  have stackInside (p : Val) (hit : (callerOwned child).Contains p) : (ownedStack c.cpu).Contains p :=
    owned_window c.stackValid (by decide) (by decide : 0 < 1880) p (owned ▸ hit)
  have outputInside (p : Val) (hit : (pointOutput child).Contains p) : (ownedStack c.cpu).Contains p := by
    rw [output] at hit
    cases again
    · exact owned_window c.stackValid (by decide) (by decide : 0 < 144) p (show (scalarFirst c.cpu).Contains p from hit)
    · exact owned_window c.stackValid (by decide) (by decide : 0 < 144) p (show (scalarSecond c.cpu).Contains p from hit)
  have steps : (callerOwned child).Disjoint (pointOutput child) := by
    rw [owned, output]
    cases again <;> exact slices_disjoint _ _ _ _ _ c.stackValid
      (by decide) (by change _ ≤ 2288; decide) (by decide) (by decide)
  have outputLink : (pointOutput child).Disjoint (entryLink child) := by
    rw [output, link]
    intro p both
    cases again
    · exact slices_disjoint _ 1880 8 2032 144 c.stackValid
        (by decide) (by change _ ≤ 2288; decide) (by decide) (by decide) p ⟨both.2,both.1⟩
    · exact slices_disjoint _ 1880 8 1888 144 c.stackValid
        (by decide) (by change _ ≤ 2288; decide) (by decide) (by decide) p ⟨both.2,both.1⟩
  have scalarAway (p : Val) (hit : (scalarInput child).Contains p) (held : (ownedStack c.cpu).Contains p) :
      False := c.immutable p (.inr (.inl (scalar ▸ hit))) (.inr held)
  have insideFull (p : Val) (hit : (ownedStack c.cpu).Contains p) : (fullStack c.cpu).Contains p :=
    slice_inside _ _ _ c.stackValid (by change 2280 ≤ 2288; decide) (by decide) p hit
  refine ⟨joined.symm ▸ slice_valid _ _ _ c.stackValid (by change 1888 ≤ 2288; decide) (by decide),
    ?_, scalar.symm ▸ loadedScalar, ?_, steps, ?_, ?_, outputLink, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [input]
    cases again
    · exact c.inputValid
    · exact slice_valid _ _ _ c.stackValid (by change 2032+144 ≤ 2288; decide) (by decide)
  · rw [output]
    cases again <;> exact slice_valid _ _ _ c.stackValid (by change _ ≤ 2288; decide) (by decide)
  · intro p both
    rw [input] at both
    cases again
    · exact c.inputStack p ⟨both.2, insideFull p (stackInside p both.1)⟩
    · exact slices_disjoint _ 0 1880 2032 144 c.stackValid
        (by decide) (by change _ ≤ 2288; decide) (by decide) (by decide) p ⟨owned ▸ both.1, both.2⟩
  · exact fun p both => scalarAway p both.2 (stackInside p both.1)
  · intro p both
    rw [input] at both
    cases again
    · exact c.inputStack p ⟨both.2, insideFull p (outputInside p both.1)⟩
    · have hit : (scalarSecond c.cpu).Contains p := by
        rw [show pointOutput child = scalarSecond c.cpu from output] at both
        exact both.1
      exact slices_disjoint _ 1888 144 2032 144 c.stackValid
        (by decide) (by change _ ≤ 2288; decide) (by decide) (by decide) p ⟨hit, both.2⟩
  · exact fun p both => scalarAway p both.2 (outputInside p both.1)
  · exact fun p hit => c.stack_read p (stackInside p hit)
  · exact fun p hit => c.stack_write p (stackInside p hit)
  · exact fun p hit => c.stack_read p (owned_window c.stackValid (by decide) (by decide : 0 < 8) p (link ▸ hit))
  · intro p hit
    rw [input] at hit
    cases again
    · exact c.input_read p hit
    · exact c.stack_read p (owned_window c.stackValid (by decide) (by decide : 0 < 144) p
        (show (scalarFirst c.cpu).Contains p from hit))
  · exact fun p hit => c.literal_read p (.inl (scalar ▸ hit))
  · exact fun p hit => c.stack_write p (outputInside p hit)

#print axioms scalar_placement

end Crypto.BlsG1InSubgroup.X86_64
