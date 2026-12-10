import Proofs.BlsG1Mul.X86StandardChildHeld

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.BlsG1Double (pointRegion Operation inputValue)
open Crypto.BlsG1Double.Standard (stages)
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 18000
set_option maxHeartbeats 500000

structure Workspace (outer : Authority) (sp : Val) : Prop where
  valid : (childWorkspace sp).Valid
  read : ∀ p, (childWorkspace sp).Contains p → canonical p = true ∧ outer.readable p
  write : ∀ p, (childWorkspace sp).Contains p → canonical p = true ∧ outer.writable p
  aligned : sp.toNat % 16 = 0

namespace DoubleChild
open Crypto.BlsG1Mul.Standard.X86_64 (childWorkspace doubleStack callSlot)

structure ImageResources (base : Val) (outer : Authority) (s : Cpu) : Prop where
  loaded : ∀ r : Crypto.BlsG1Double.Standard.X86_64.Image, Crypto.X86_64.FieldReplay.loaded r.bytes (r.address (doubleBase base)) s
  extent : ∀ r : Crypto.BlsG1Double.Standard.X86_64.Image, (Crypto.BlsG1Double.Standard.X86_64.imageRegion (doubleBase base) r).Valid
  execute : ∀ (r : Crypto.BlsG1Double.Standard.X86_64.Image) j, j < byteLength r.bytes →
    canonical (r.address (doubleBase base) + BitVec.ofNat 64 j) = true ∧
      outer.executable (r.address (doubleBase base) + BitVec.ofNat 64 j)
  outside : ∀ r p, (Crypto.BlsG1Double.Standard.X86_64.imageRegion (doubleBase base) r).Contains p → ¬(childWorkspace (s.regs.get .rsp)).Contains p
  callee : ∀ stage ∈ stages, canonical (Crypto.BlsG1Double.Standard.X86_64.callee (doubleBase base) stage) = true
  resume : ∀ offset ∈ Crypto.BlsG1Double.StandardImage.x86Calls, canonical (Crypto.BlsG1Double.Standard.X86_64.resume (doubleBase base) offset) = true

structure PoolResources (base : Val) (outer : Authority) (parent child : Cpu) : Prop where
  valid : ∀ op, (Crypto.BlsG1Double.Standard.X86_64.poolRegion (doubleBase base) op).Valid
  outside : ∀ op p, (Crypto.BlsG1Double.Standard.X86_64.poolRegion (doubleBase base) op).Contains p → ¬(childWorkspace (parent.regs.get .rsp)).Contains p
  read : ∀ op p, (Crypto.BlsG1Double.Standard.X86_64.poolRegion (doubleBase base) op).Contains p → canonical p = true ∧ outer.readable p
  modulus : ∀ op, readWords (byteView child.mem) (Crypto.BlsG1Double.Standard.X86_64.poolRegion (doubleBase base) op).base = modulusWords
  inverse : child.mem.readSize .q ((Crypto.BlsG1Double.Standard.X86_64.poolRegion (doubleBase base) .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem invocation (base : Val) (outer : Authority) (s : Cpu) (live : s.ms = none)
    (work : Workspace outer (s.regs.get .rsp))
    (image : ImageResources base outer s)
    (loaded : ∀ r : Crypto.BlsG1Double.Standard.X86_64.Image, Crypto.X86_64.FieldReplay.loaded r.bytes (r.address (doubleBase base)) (doubleEntry base s))
    (pool : PoolResources base outer s (doubleEntry base s))
    (returnPC : canonical (base+213#64) = true)
    (value : ∀ i, inputValue (Crypto.BlsG1Double.Standard.X86_64.layout (doubleEntry base s)) (byteView (doubleEntry base s).mem) i < modulus) :
    ∃ c : Crypto.BlsG1Double.Standard.X86_64.Invocation (doubleBase base), c.cpu = doubleEntry base s ∧
      Crypto.BlsFp6Mul.X86_64.Subset c.authority outer := by
  let t := doubleEntry base s
  let sc := Crypto.BlsG1Double.Standard.X86_64.scopeAt (doubleBase base) t
  let authority := clippedAuthority outer sc (doubleCode base)
  have parts := child_layouts base s live
  have valid := workspace_regions_valid (s.regs.get .rsp) work.valid
  have split := workspace_regions_disjoint (s.regs.get .rsp) work.valid
  have inside := workspace_regions_inside (s.regs.get .rsp) work.valid
  have sourceInside (p) (hit : (pointRegion (Crypto.BlsG1Double.Standard.X86_64.layout t).source).Contains p) :
      (childWorkspace (s.regs.get .rsp)).Contains p := by rw [parts.2.2.1] at hit; exact inside.2.2.2.1 p hit
  have outInside (p) (hit : (pointRegion (Crypto.BlsG1Double.Standard.X86_64.layout t).destination).Contains p) :
      (childWorkspace (s.regs.get .rsp)).Contains p := by rw [parts.2.2.2.1] at hit; exact inside.2.2.2.2.2 p hit
  have stackInside (p) (hit : (Crypto.BlsG1Double.Standard.X86_64.stackRegion t).Contains p) :
      (childWorkspace (s.regs.get .rsp)).Contains p := by rw [parts.1] at hit; exact inside.2.1 p hit
  have linkInside (p) (hit : (Crypto.BlsG1Double.Standard.X86_64.linkRegion t).Contains p) :
      (childWorkspace (s.regs.get .rsp)).Contains p := by rw [parts.2.1] at hit; exact inside.2.2.1 p hit
  have args := double_args_effect s live
  have stack : t.regs.get .rsp = s.regs.get .rsp-8#64 := by
    simp (config := {decide := true}) [t,doubleEntry,called,Regs.get_set_same,args.stack]
  have aligned8 : (s.regs.get .rsp).toNat % 8 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), work.aligned]
  refine ⟨{
    cpu := t
    authority := authority
    pc := rfl
    live := args.live
    code := loaded
    codeExtent := image.extent
    codeRights := fun r =>
      let rights := double_code_authority base s outer live work.valid image.extent image.execute image.outside r
      ⟨rights.code, rights.separate⟩
    sourceValid := parts.2.2.1.symm ▸ valid.2.2.2.1
    outputValid := parts.2.2.2.1.symm ▸ valid.2.2.2.2.2
    stackValid := parts.1.symm ▸ valid.2.1
    poolValid := pool.valid
    linkValid := parts.2.1.symm ▸ valid.2.2.1
    stackSource := by rw [parts.1,parts.2.2.1]; exact split.2.2.2.2.2.1
    stackOutput := by rw [parts.1,parts.2.2.2.1]; exact split.2.2.2.2.2.2.1
    stackLink := by rw [parts.1,parts.2.1]; exact split.2.2.2.2.1
    stackPool := fun op p h => pool.outside op p h.2 (stackInside p h.1)
    stackCode := fun r p h => image.outside r p h.2 (stackInside p h.1)
    outLink := by
      rw [parts.2.2.2.1,parts.2.1]
      exact fun p h => split.2.2.2.2.2.2.2.2.2.1 p h.symm
    outPool := fun op p h => pool.outside op p h.2 (outInside p h.1)
    outCode := fun r p h => image.outside r p h.2 (outInside p h.1)
    aliases := .inr (by rw [parts.2.2.2.1,parts.2.2.1]; exact fun p h => split.2.2.2.2.2.2.2.2.2.2.2.1 p h.symm)
    readSource := clipped_readable _ _ _ _ (fun p h => work.read p (sourceInside p h)) (double_source_held (doubleBase base) t)
    readStack := clipped_readable _ _ _ _ (fun p h => work.read p (stackInside p h)) (fun p hit => .inr (.inr hit))
    readPool := fun op => clipped_readable _ _ _ _ (pool.read op) (fun p hit => .inl (.inr (.inl ⟨op,hit⟩)))
    readLink := clipped_readable _ _ _ _ (fun p h => work.read p (linkInside p h)) (fun p hit => .inl (.inr (.inr (.inl hit))))
    writeStack := clipped_writable _ _ _ _ (fun p h => work.write p (stackInside p h)) (double_stack_held (doubleBase base) t)
    writeOutput := clipped_writable _ _ _ _ (fun p h => work.write p (outInside p h)) (double_output_held (doubleBase base) t)
    alignedSource := parts.2.2.1.symm ▸ aligned8
    alignedOutput := ?_
    alignedStack := ?_
    returnCanonical := ?_
    calleeCanonical := image.callee
    resumeCanonical := image.resume
    canonicalInput := value
    modulusMatches := pool.modulus
    inverseMatches := pool.inverse
    scopeAuthority := double_scoped_authority base s outer
  }, rfl,clipped_subset _ _ _⟩
  · rw [parts.2.2.2.1, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned8]
    decide
  · rw [stack,BitVec.toNat_sub,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),Nat.add_mod,work.aligned]
    decide
  · rw [parts.2.1]
    change canonical ((doubleEntry base s).mem.readSize .q (s.regs.get .rsp-8#64)) = true
    simp only [doubleEntry,called,args.stack]
    rw [readSize_writeSize_q]
    exact returnPC

#print axioms invocation
end DoubleChild
end Crypto.BlsG1Mul.Standard.X86_64
