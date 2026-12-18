import Proofs.BlsFp2Sgn0.X86ChildScope

namespace Crypto.BlsFp2Sgn0.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (disjoint_subsets)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority child_scoped)
open Crypto.BlsFpCanonical.X86_64.StandardCall (codeRegion multiplyCodeRegion)

variable {base : Val} {parent : Invocation base} {upper : Bool} {actual : Cpu}

private theorem input_part (g : ChildPoint parent upper actual) (p : Val) :
    (Crypto.BlsFpCanonical.X86_64.StandardCall.inputRegion actual).Contains p → (inputRegion parent.cpu).Contains p := by
  rw [g.input_region]
  exact g.coefficient_inside p

private theorem stack_part (g : ChildPoint parent upper actual) (p : Val) :
    (Crypto.BlsFpCanonical.X86_64.StandardCall.wideStack actual).Contains p → (wideStack parent.cpu).Contains p := by
  rw [g.frame]
  exact parent.component_frame_inside p

private theorem slot_part (g : ChildPoint parent upper actual) (p : Val) :
    (Crypto.BlsFpCanonical.X86_64.StandardCall.outputRegion actual).Contains p → (wideStack parent.cpu).Contains p := by
  rw [g.output_region]
  exact g.slot_in_frame p

theorem ChildPoint.slot_apart (g : ChildPoint parent upper actual) :
    (Crypto.BlsFpCanonical.X86_64.StandardCall.outputRegion actual).Disjoint (Crypto.BlsFpCanonical.X86_64.StandardCall.inputRegion actual) :=
  disjoint_subsets parent.stackInput (slot_part g) (input_part g)

private theorem child_stack_aligned (g : ChildPoint parent upper actual) : (stack actual).toNat % 16 = 8 := by
  rw [g.sp, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  have start := parent.stackAlign
  change (2 ^ 64 - 112 + (stack parent.cpu).toNat) % 16 = 8
  omega

private theorem child_output_aligned (_ : ChildPoint parent upper actual) : (scratch parent.cpu).base.toNat % 8 = 0 := by
  rw [scratch_address, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  have start := parent.stackAlign
  change (2 ^ 64 - 104 + (stack parent.cpu).toNat) % 8 = 0
  omega

private theorem child_input_aligned (_ : ChildPoint parent upper actual) : (coefficient parent.cpu upper).base.toNat % 8 = 0 := by
  cases upper <;> simp [coefficient, Crypto.HMACSHA256.regionSlice, parent.inputAlign, BitVec.toNat_add,
    Nat.add_mod]

private def readProtected (scope : BorrowScope) (a : Authority) (p : Val)
    (grant : canonical p = true ∧ a.readable p) (held : scope.protected p) :
    canonical p = true ∧ (childAuthority a scope).readable p := ⟨grant.1, grant.2, held⟩

private def writeExclusive (scope : BorrowScope) (a : Authority) (p : Val)
    (grant : canonical p = true ∧ a.writable p) (held : scope.exclusive p) :
    canonical p = true ∧ (childAuthority a scope).writable p := ⟨grant.1, grant.2, held⟩

def ChildPoint.invocation (g : ChildPoint parent upper actual) : Crypto.BlsFpCanonical.X86_64.StandardCall.Invocation (canonicalBase base) where
  cpu := actual
  authority := childAuthority parent.authority (childScope base actual)
  pc := g.pc
  live := g.live
  code := g.images .wrapper
  multiplyImage := g.images .callee
  stackAlign := child_stack_aligned g
  inputAlign := by rw [g.input_region]; exact child_input_aligned g
  outputAlign := by rw [g.output_region]; exact child_output_aligned g
  constantsAlign := parent.constantAlign
  stackValid := by rw [g.frame]; exact parent.component_valid
  codeValid := parent.imageValid (.child .wrapper)
  calleeValid := parent.imageValid (.child .callee)
  inputValid := by rw [g.input_region]; exact g.coefficient_valid
  outputValid := by rw [g.output_region]; exact g.slot_valid
  constantsValid := parent.constantsValid
  stackInput := disjoint_subsets parent.stackInput (stack_part g) (input_part g)
  stackOutput := by rw [g.frame, g.output_region]; exact parent.component_separate
  stackConstants := disjoint_subsets parent.stackConstants (stack_part g) (fun _ h => h)
  stackCode := disjoint_subsets (parent.stackImages (.child .wrapper)) (stack_part g) (fun _ h => h)
  stackCallee := disjoint_subsets (parent.stackImages (.child .callee)) (stack_part g) (fun _ h => h)
  outputCode := disjoint_subsets (parent.stackImages (.child .wrapper)) (slot_part g) (fun _ h => h)
  outputCallee := disjoint_subsets (parent.stackImages (.child .callee)) (slot_part g) (fun _ h => h)
  shares := g.slot_apart
  outputConstants := disjoint_subsets parent.stackConstants (slot_part g) (fun _ h => h)
  codeRights := fun p h => ⟨(parent.imageRights (.child .wrapper) p h).1,
    (parent.imageRights (.child .wrapper) p h).2, .inl (.inl h)⟩
  calleeRights := fun p h => ⟨(parent.imageRights (.child .callee) p h).1,
    (parent.imageRights (.child .callee) p h).2, .inl (.inr (.inl h))⟩
  codeReadOnly := fun p readable writable => parent.codeReadOnly p readable.1 writable.1
  readInput := fun p hit => readProtected _ _ p (parent.readInput p (input_part g p hit))
    (.inl (.inr (.inr (.inr (.inr ⟨hit, fun out => g.slot_apart p ⟨out, hit⟩⟩)))))
  readConstants := fun p hit => readProtected _ _ p (parent.readConstants p hit) (.inl (.inr (.inr (.inl hit))))
  readStack := fun p hit => readProtected _ _ p (parent.readStack p (stack_part g p hit)) (g.frame_shared p hit)
  writeStack := by
    intro p hit
    apply writeExclusive (childScope base actual) _ p _ (Or.inl hit)
    rw [g.owned] at hit
    exact parent.writeStack p (g.owned_inside p hit)
  writeOutput := by
    intro p hit
    apply writeExclusive (childScope base actual) _ p _ (Or.inr hit)
    rw [g.output_region] at hit
    exact parent.writeStack p (g.slot_in_owned p hit)
  returnCanonical := g.target
  inputCanonical := by rw [g.input_region]; exact g.inputCanonical
  modulusImage := g.modulusImage
  inverseImage := g.inverseImage

end Crypto.BlsFp2Sgn0.X86_64
