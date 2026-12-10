import Proofs.BlsG1Mul.X86ADXAddInvocation
import Proofs.BlsG1Mul.X86BoundaryRegisters

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX.AddChild
open X86 Crypto.Baseline
open Crypto.BlsG1Double (pointRegion Operation)
open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Add.Standard (stages)
open Crypto.BlsG1Add.X86_64 (layout)
open Crypto.BlsG1Add.Standard.X86_64.ADX (Invocation imageRegion poolRegion oneRegion stackRegion linkRegion
  scopeAt callee resume)
open Crypto.BlsG1Mul.Standard.X86_64 (Workspace childWorkspace workspace_regions_valid workspace_regions_disjoint workspace_regions_inside clippedAuthority clipped_readable clipped_writable clipped_subset)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Mul.Standard.X86_64 (clipped_scoped clipped_code_authority)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

structure FinalOutput (base : Val) (outer : Authority) (s : Cpu) : Prop where
  valid : (pointRegion (s.regs.get .rbx)).Valid
  aligned : (s.regs.get .rbx).toNat % 8 = 0
  write : ∀ p, (pointRegion (s.regs.get .rbx)).Contains p → canonical p = true ∧ outer.writable p
  workspace : (pointRegion (s.regs.get .rbx)).Disjoint (childWorkspace (s.regs.get .rsp))
  code : ∀ r, (pointRegion (s.regs.get .rbx)).Disjoint (imageRegion (addBase base) r)
  pool : ∀ op, (pointRegion (s.regs.get .rbx)).Disjoint (poolRegion (addBase base) op)
  one : (pointRegion (s.regs.get .rbx)).Disjoint (oneRegion (addBase base))

theorem final_invocation (base : Val) (outer : Authority) (s : Cpu) (live : s.ms = none)
    (work : Workspace outer (s.regs.get .rsp))
    (image : ImageResources base outer s) (output : FinalOutput base outer s)
    (load : ∀ r : ChildImage, loaded r.bytes (r.address (addBase base)) (finalEntry base s))
    (pool : PoolResources base outer s (finalEntry base s))
    (returnPC : canonical (base+687#64) = true)
    (value : ∀ second i, inputValue (layout (finalEntry base s)) (byteView (finalEntry base s).mem) second i < modulus) :
    ∃ c : Invocation (addBase base), c.cpu = finalEntry base s ∧ Crypto.BlsFp6Mul.X86_64.Subset c.authority outer := by
  let t := finalEntry base s
  let sc := scopeAt (addBase base) t
  let authority := clippedAuthority outer sc (addCode base)
  obtain ⟨stackEq,linkEq,leftEq,rightEq,destEq⟩ := final_layouts base s live
  have valid := workspace_regions_valid (s.regs.get .rsp) work.valid
  obtain ⟨stackLink,stackLeft,stackRight,_,_,_,_,linkLeft,linkRight,_,_,_,_⟩ :=
    workspace_regions_disjoint (s.regs.get .rsp) work.valid
  have inside := workspace_regions_inside (s.regs.get .rsp) work.valid
  have srcEq (second : Bool) : source (layout t) second = s.regs.get .rsp + (if second then 144#64 else 0#64) := by
    cases second
    · simpa only [Bool.false_eq_true,if_false,BitVec.add_zero] using leftEq
    · exact rightEq
  have stackInside (p) (hit : (stackRegion t).Contains p) :
      (childWorkspace (s.regs.get .rsp)).Contains p := by rw [stackEq] at hit; exact inside.1 p hit
  have linkInside (p) (hit : (linkRegion t).Contains p) :
      (childWorkspace (s.regs.get .rsp)).Contains p := by rw [linkEq] at hit; exact inside.2.2.1 p hit
  have writeOut (p) (hit : (pointRegion (layout t).destination).Contains p) :
      canonical p = true ∧ outer.writable p := by rw [destEq] at hit; exact output.write p hit
  have stack : t.regs.get .rsp = s.regs.get .rsp-8#64 := final_entry_sp base s live
  have aligned8 : (s.regs.get .rsp).toNat % 8 = 0 := by rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), work.aligned]
  refine ⟨{
    cpu := t
    authority := authority
    pc := rfl
    live := (final_arguments_effect s live).live
    code := load
    codeExtent := image.extent
    codeRights := fun r => by
      have rights := clipped_code_authority outer sc (addCode base) r.bytes (r.address (addBase base)) (image.execute r)
        (fun j fit => ⟨r,caller_region_contains_offset _ (image.extent r) j fit⟩)
        (fun p ⟨r',hit⟩ exclusive => by
          change (pointRegion (layout t).destination).Contains p ∨ (stackRegion t).Contains p at exclusive
          rcases exclusive with out | st
          · rw [destEq] at out
            exact output.code r' p ⟨out,hit⟩
          · exact image.outside r' p hit (stackInside p st))
      exact ⟨rights.code,rights.separate⟩
    sourceValid := ?_
    outputValid := destEq.symm ▸ output.valid
    stackValid := stackEq.symm ▸ valid.1
    poolValid := pool.valid
    oneValid := pool.oneValid
    linkValid := linkEq.symm ▸ valid.2.2.1
    stackSource := ?_
    stackOutput := fun p h => output.workspace p ⟨destEq ▸ h.2,stackInside p h.1⟩
    stackLink := by rw [stackEq,linkEq]; exact stackLink
    stackPool := fun op p h => pool.outside op p h.2 (stackInside p h.1)
    stackOne := fun p h => pool.oneOutside p h.2 (stackInside p h.1)
    stackCode := fun r p h => image.outside r p h.2 (stackInside p h.1)
    outLink := fun p h => output.workspace p ⟨destEq ▸ h.1,linkInside p h.2⟩
    outPool := fun op p h => output.pool op p ⟨destEq ▸ h.1,h.2⟩
    outOne := fun p h => output.one p ⟨destEq ▸ h.1,h.2⟩
    outCode := fun r p h => output.code r p ⟨destEq ▸ h.1,h.2⟩
    aliases := ?_
    readSource := ?_
    readStack := clipped_readable _ _ _ _ (fun p h => work.read p (stackInside p h)) (fun p hit => .inr (.inr hit))
    readPool := fun op => clipped_readable _ _ _ _ (pool.read op) (fun p hit => .inl (.inr (.inl ⟨op,hit⟩)))
    readOne := clipped_readable _ _ _ _ pool.oneRead (fun p hit => .inl (.inr (.inr (.inl hit))))
    readLink := clipped_readable _ _ _ _ (fun p h => work.read p (linkInside p h)) (fun p hit => .inl (.inr (.inr (.inr (.inl hit)))))
    writeStack := clipped_writable _ _ _ _ (fun p h => work.write p (stackInside p h)) (add_stack_held (addBase base) t)
    writeOutput := clipped_writable _ _ _ _ writeOut (add_output_held (addBase base) t)
    alignedSource := ?_
    alignedOutput := destEq.symm ▸ output.aligned
    alignedStack := ?_
    returnCanonical := ?_
    calleeCanonical := image.callee
    resumeCanonical := image.resume
    canonicalInput := value
    oneMatches := pool.one
    doubleCanonical := image.double
    selectorCanonical := image.selector
    doubleResume := image.doubleResume
    selectorResume := image.selectorResume
    modulusMatches := pool.modulus
    inverseMatches := pool.inverse
    scopeAuthority := clipped_scoped outer sc (addCode base) (fun p hit => Or.inl (Or.inl hit))
  }, rfl,clipped_subset _ _ _⟩
  · intro second
    cases second
    · rw [srcEq false]; simpa using valid.2.2.2.1
    · rw [srcEq true]; exact valid.2.2.2.2.1
  · intro second
    rw [stackEq]
    cases second
    · rw [srcEq false]; simpa using stackLeft
    · rw [srcEq true]; exact stackRight
  · intro second
    apply Or.inr
    rw [destEq]
    cases second
    · simp only [srcEq false,Bool.false_eq_true,if_false,BitVec.add_zero]; exact fun p h => output.workspace p ⟨h.1,inside.2.2.2.1 p h.2⟩
    · simp only [srcEq true,if_true]; exact fun p h => output.workspace p ⟨h.1,inside.2.2.2.2.1 p h.2⟩
  · intro second
    apply clipped_readable _ _ _ _ _ (add_source_held (addBase base) t second)
    intro p h
    apply work.read p
    cases second
    · simp only [srcEq false,Bool.false_eq_true,if_false,BitVec.add_zero] at h; exact inside.2.2.2.1 p h
    · rw [srcEq true] at h; exact inside.2.2.2.2.1 p h
  · intro second
    rw [srcEq, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned8]
    cases second <;> decide
  · rw [stack,BitVec.toNat_sub,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),Nat.add_mod,work.aligned]
    decide
  · rw [final_entry_link base s live]
    exact returnPC

#print axioms final_invocation
end Crypto.BlsG1Mul.Standard.X86_64.ADX.AddChild
