import Proofs.KzgComputeChallenge.ARMAdmission
import Proofs.KzgComputeBlobKzgProof.ARMValidateSpace

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Word} {s u : State} {n : Nat}


open Crypto.BlsFp12Mul.ARM64 (view restrict_byte_write restrict_byte_read)
open Crypto.KzgValidateG1.ARM64 (pointBase scopeAt stack output Resources)
open Crypto.BlsKeyValidatePoint.ARM64 (ImmutablePool SubgroupStatic ParserResources)

noncomputable def clipped (base : Word) (u : State) :=
  view (scopeAt (validateBase base) u) u

structure ValidationLoad (c : Invocation rom base s n) : Prop where
  alignment : (buffers s n).z.toNat % 8 = 0
  covered : CoversValidate rom base
  image : ∀ u, SameImage rom base s u →
    Crypto.KzgValidateG1.ARM64.ComputeChallengeImage (validateBase base) (clipped base u)

variable {c : Invocation rom base s n}
    (load : ValidationLoad c) (h : AtCall c u) (args : ValidateArgs base s u n)

include load h args in
theorem validation_resources :
    Resources (validateBase base) (clipped base u) := by
  let v := clipped base u
  let addr := validateBase base
  let sc := scopeAt addr u
  have image := load.image u h.fixed
  have route := args.delegate h load.covered
  have access (p : Address) (held : sc.protected p) : v.mem.canRead p 1 = true :=
    restrict_byte_read held (h.read p (route.protects p held))
  have write (p : Address) (held : sc.exclusive p) : v.mem.canWrite p 1 = true :=
    restrict_byte_write held (h.write p (route.exclusive p held))
  have inside : ∀ p, (Crypto.BlsKeyValidatePoint.ARM64.stack v).Contains p → (stack u).Contains p := by
    have fits := stack_child (used := 0) (depth := 2640) h.room (by decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] at fits
    exact fits
  have apart (p : Address) (hit : (Crypto.BlsKeyValidatePoint.ARM64.stack v).Contains p) :
      ¬sc.shared p := args.apart h load.covered p (.inl (inside p hit))
  have pool (r : Region) (valid : r.Valid) (shared : ∀ p, r.Contains p → sc.shared p) :
      ImmutablePool v r :=
    ⟨valid,fun p hit => apart p hit.1 (shared p hit.2),
      fun p hit => access p (.inl (shared p hit))⟩
  have parser : ParserResources (pointBase addr) v := by
    refine {
      stackAvailable := Nat.le_trans (by decide : 2640 ≤ 2736) h.room
      alignedStack := by
        change u.spAligned = true
        simp [Arm64.State.spAligned,Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask h.align]
      alignedInput := by
        change (Crypto.BlsG1Uncompress.ARM64.input u).base.toNat % 8 = 0
        rw [args.input_area]
        exact load.alignment
      inputValid := by
        change (Crypto.BlsG1Uncompress.ARM64.input u).Valid
        rw [args.input_area]
        exact h.ready.encoded
      stackInput := fun p hit => apart p hit.1 (.inr (.inl hit.2))
      stackCode := fun i p hit => apart p hit.1 (.inr (.inr (.inr (.inl ⟨i,hit.2⟩))))
      stackLiteral := fun i p hit => apart p hit.1 (.inr (.inr (.inr (.inr (.inl ⟨i,hit.2⟩)))))
      inputRead := fun p hit => access p (.inl (.inr (.inl hit)))
      stackRead := fun p hit => access p (.inr (.inl (inside p hit)))
      stackWrite := fun p hit => write p (.inl (inside p hit))
      literalRead := fun i p hit => access p (.inl (.inr (.inr (.inr (.inr (.inl ⟨i,hit⟩))))))
      alignedEntry := image.parser.alignedEntry
      alignedLink := image.parser.alignedLink
      codeValid := image.parser.codeValid
      literalValid := image.parser.literalValid
      literalAligned := image.parser.literalAligned
      loaded := image.parser.loaded
      literals := image.parser.literals
    }
  have group : SubgroupStatic (pointBase addr) v := by
    refine {
      aligned := image.subgroup.aligned
      code := image.subgroup.code
      codeValid := image.subgroup.codeValid
      footprintValid := image.subgroup.footprintValid
      doublesValue := image.subgroup.doublesValue
      addsValue := image.subgroup.addsValue
      doubleInverse := image.subgroup.doubleInverse
      addInverse := image.subgroup.addInverse
      oneValue := image.subgroup.oneValue
      productValue := image.subgroup.productValue
      productInverse := image.subgroup.productInverse
      sumValue := image.subgroup.sumValue
      sumAligned := image.subgroup.sumAligned
      betaValue := image.subgroup.betaValue
      betaAligned := image.subgroup.betaAligned
      scalarValue := image.subgroup.scalarValue
      codeAway := fun op p z => apart p z.1 (.inr (.inr (.inr (.inr (.inr (.inl ⟨op,z.2⟩))))))
      footprintAway := fun op p z => apart p z.1 (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨op,z.2⟩)))))))
      doubles := fun op => pool _ (image.subgroup.doublesValid op) (fun p hit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨op,hit⟩)))))))))
      adds := fun op => pool _ (image.subgroup.addsValid op) (fun p hit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨op,hit⟩))))))))))
      one := pool _ image.subgroup.oneValid (fun p hit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit)))))))))))
      product := pool _ image.subgroup.productValid (fun p hit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit))))))))))))
      sum := pool _ image.subgroup.sumValid (fun p hit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit)))))))))))))
      beta := pool _ image.subgroup.betaValid (fun p hit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit))))))))))))))
      scalar := pool _ image.subgroup.scalarValid (fun p hit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hit))))))))))))))
    }
  have valid : (output u).Valid := by rw [args.output_area]; exact h.ready.point_valid
  have aligned : (output u).base.toNat % 8 = 0 := by rw [args.output_area]; exact h.ready.point_aligned
  refine ⟨args.pc,h.live,image.outerImage,image.pointImage,image.entryAligned,h.link,h.room,
    fun p st => args.apart h load.covered p (.inl st),
    fun p st => access p (.inr (.inl st)),fun p st => write p (.inl st),valid,aligned,
    ?_,fun p hit => write p (.inr hit),parser,group⟩
  intro p hit
  rintro (shared | st)
  · exact args.apart h load.covered p (.inr hit) shared
  · exact args.stack_point h p ⟨st,hit⟩

def validationCall : Crypto.KzgValidateG1.ARM64.Call (validateBase base) :=
  ⟨u,validation_resources load h args⟩

#print axioms validation_resources
end Crypto.Kzg.ComputeBlobKzgProof.ARM64
