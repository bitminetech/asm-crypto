import Proofs.BlsG1Mul.X86ADXDoubleInvocation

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
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

abbrev ChildImage := Crypto.BlsG1Add.Standard.X86_64.ADX.Image

structure ImageResources (base : Val) (outer : Authority) (s : Cpu) : Prop where
  loaded : ∀ r : ChildImage, loaded r.bytes (r.address (addBase base)) s
  extent : ∀ r : ChildImage, (imageRegion (addBase base) r).Valid
  execute : ∀ (r : ChildImage) j, j < byteLength r.bytes →
    canonical (r.address (addBase base) + BitVec.ofNat 64 j) = true ∧
      outer.executable (r.address (addBase base) + BitVec.ofNat 64 j)
  outside : ∀ r p, (imageRegion (addBase base) r).Contains p → ¬(childWorkspace (s.regs.get .rsp)).Contains p
  callee : ∀ stage ∈ stages, canonical (callee (addBase base) stage) = true
  resume : ∀ offset ∈ Crypto.BlsG1Add.StandardImage.x86ADXCalls, canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) offset) = true
  double : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.Image.address (addBase base) .double) = true
  selector : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.Image.address (addBase base) .selector) = true
  doubleResume : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) 792) = true
  selectorResume : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) 806) = true

structure PoolResources (base : Val) (outer : Authority) (parent child : Cpu) : Prop where
  valid : ∀ op, (poolRegion (addBase base) op).Valid
  outside : ∀ op p, (poolRegion (addBase base) op).Contains p → ¬(childWorkspace (parent.regs.get .rsp)).Contains p
  read : ∀ op p, (poolRegion (addBase base) op).Contains p → canonical p = true ∧ outer.readable p
  modulus : ∀ op, readWords (byteView child.mem) (poolRegion (addBase base) op).base = modulusWords
  inverse : child.mem.readSize .q ((poolRegion (addBase base) .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (oneRegion (addBase base)).Valid
  oneOutside : ∀ p, (oneRegion (addBase base)).Contains p → ¬(childWorkspace (parent.regs.get .rsp)).Contains p
  oneRead : ∀ p, (oneRegion (addBase base)).Contains p → canonical p = true ∧ outer.readable p
  one : (readWords (byteView child.mem) (oneRegion (addBase base)).base).value = 2^384 % Crypto.BlsFpNeg.modulus

theorem invocation (base : Val) (outer : Authority) (s : Cpu) (live : s.ms = none)
    (work : Workspace outer (s.regs.get .rsp))
    (image : ImageResources base outer s)
    (load : ∀ r : ChildImage, loaded r.bytes (r.address (addBase base)) (addEntry base s))
    (pool : PoolResources base outer s (addEntry base s))
    (returnPC : canonical (base+483#64) = true)
    (value : ∀ second i, inputValue (layout (addEntry base s)) (byteView (addEntry base s).mem) second i < modulus) :
    ∃ c : Invocation (addBase base), c.cpu = addEntry base s ∧ Crypto.BlsFp6Mul.X86_64.Subset c.authority outer := by
  let t := addEntry base s
  let sc := scopeAt (addBase base) t
  let authority := clippedAuthority outer sc (addCode base)
  obtain ⟨_,_,_,_,stackEq,linkEq,leftEq,rightEq,destEq⟩ := child_layouts base s live
  have valid := workspace_regions_valid (s.regs.get .rsp) work.valid
  obtain ⟨stackLink,stackDest,stackRight,stackLeft,_,_,_,linkDest,_,_,destRight,destLeft,_⟩ :=
    workspace_regions_disjoint (s.regs.get .rsp) work.valid
  have inside := workspace_regions_inside (s.regs.get .rsp) work.valid
  have srcEq (second : Bool) : source (layout t) second = s.regs.get .rsp + (if second then 144#64 else 288#64) := by
    cases second
    · exact leftEq
    · exact rightEq
  have outInside (p) (hit : (pointRegion (layout t).destination).Contains p) :
      (childWorkspace (s.regs.get .rsp)).Contains p := by rw [destEq] at hit; exact inside.2.2.2.1 p hit
  have stackInside (p) (hit : (stackRegion t).Contains p) :
      (childWorkspace (s.regs.get .rsp)).Contains p := by rw [stackEq] at hit; exact inside.1 p hit
  have linkInside (p) (hit : (linkRegion t).Contains p) :
      (childWorkspace (s.regs.get .rsp)).Contains p := by rw [linkEq] at hit; exact inside.2.2.1 p hit
  have args := add_args_effect s live
  have stack : t.regs.get .rsp = s.regs.get .rsp-8#64 := by
    simp (config := {decide := true}) [t,addEntry,called,Regs.get_set_same,args.stack]
  have aligned8 : (s.regs.get .rsp).toNat % 8 = 0 := by rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), work.aligned]
  refine ⟨{
    cpu := t
    authority := authority
    pc := rfl
    live := args.live
    code := load
    codeExtent := image.extent
    codeRights := fun r =>
      let rights := add_code_authority base s outer live work.valid image.extent image.execute image.outside r
      ⟨rights.code, rights.separate⟩
    sourceValid := ?_
    outputValid := destEq.symm ▸ valid.2.2.2.1
    stackValid := stackEq.symm ▸ valid.1
    poolValid := pool.valid
    oneValid := pool.oneValid
    linkValid := linkEq.symm ▸ valid.2.2.1
    stackSource := ?_
    stackOutput := by rw [stackEq,destEq]; exact stackDest
    stackLink := by rw [stackEq,linkEq]; exact stackLink
    stackPool := fun op p h => pool.outside op p h.2 (stackInside p h.1)
    stackOne := fun p h => pool.oneOutside p h.2 (stackInside p h.1)
    stackCode := fun r p h => image.outside r p h.2 (stackInside p h.1)
    outLink := by rw [destEq,linkEq]; exact fun p h => linkDest p h.symm
    outPool := fun op p h => pool.outside op p h.2 (outInside p h.1)
    outOne := fun p h => pool.oneOutside p h.2 (outInside p h.1)
    outCode := fun r p h => image.outside r p h.2 (outInside p h.1)
    aliases := ?_
    readSource := ?_
    readStack := clipped_readable _ _ _ _ (fun p h => work.read p (stackInside p h)) (fun p hit => .inr (.inr hit))
    readPool := fun op => clipped_readable _ _ _ _ (pool.read op) (fun p hit => .inl (.inr (.inl ⟨op,hit⟩)))
    readOne := clipped_readable _ _ _ _ pool.oneRead (fun p hit => .inl (.inr (.inr (.inl hit))))
    readLink := clipped_readable _ _ _ _ (fun p h => work.read p (linkInside p h)) (fun p hit => .inl (.inr (.inr (.inr (.inl hit)))))
    writeStack := clipped_writable _ _ _ _ (fun p h => work.write p (stackInside p h)) (add_stack_held (addBase base) t)
    writeOutput := clipped_writable _ _ _ _ (fun p h => work.write p (outInside p h)) (add_output_held (addBase base) t)
    alignedSource := ?_
    alignedOutput := destEq.symm ▸ aligned8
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
    scopeAuthority := add_scoped_authority base s outer
  }, rfl,clipped_subset _ _ _⟩
  · intro second
    cases second
    · rw [srcEq false]; exact valid.2.2.2.2.2
    · rw [srcEq true]; exact valid.2.2.2.2.1
  · intro second
    rw [stackEq]
    cases second
    · rw [srcEq false]; exact stackLeft
    · rw [srcEq true]; exact stackRight
  · intro second
    apply Or.inr
    rw [destEq]
    cases second
    · rw [srcEq false]; exact destLeft
    · rw [srcEq true]; exact destRight
  · intro second
    apply clipped_readable _ _ _ _ _ (add_source_held (addBase base) t second)
    intro p h
    apply work.read p
    cases second
    · rw [srcEq false] at h; exact inside.2.2.2.2.2 p h
    · rw [srcEq true] at h; exact inside.2.2.2.2.1 p h
  · intro second
    rw [srcEq, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned8]
    cases second <;> decide
  · rw [stack,BitVec.toNat_sub,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),Nat.add_mod,work.aligned]
    decide
  · rw [linkEq]
    change canonical ((addEntry base s).mem.readSize .q (s.regs.get .rsp-8#64)) = true
    simp only [addEntry,called,args.stack]
    rw [readSize_writeSize_q]
    exact returnPC

#print axioms invocation
end Crypto.BlsG1Mul.Standard.X86_64.ADX.AddChild
