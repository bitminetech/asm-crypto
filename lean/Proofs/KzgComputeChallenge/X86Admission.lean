import Proofs.KzgComputeChallenge.X86ValidateSpace

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

namespace Crypto.KzgValidateG1.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid slices_disjoint)
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerLink callerOutput callerEncoded CallerImage linkedCode linkedLiteral)
open Crypto.BlsKeyValidatePoint.X86_64 (parserBase subgroupBase fullStack CallSite SubgroupLiterals byteView_cells)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)
open Crypto.BlsG1Mul.Standard.X86_64 (clippedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.X86_64 (DataByte)

structure ComputeChallengeImage (adx : Bool) (base : Val) (s : Cpu) (actual : Authority) : Prop where
  imageValid : (imageRegion adx base).Valid
  pointValid : (BlsKeyValidatePoint.X86_64.imageRegion adx (pointBase base) (.inl ())).Valid
  ownCode : loaded (bytes adx) base s
  pointCode : loaded (BlsKeyValidatePoint.X86_64.bytes adx) (pointBase base) s
  parser : CallerImage adx (parserBase (pointBase base)) s
  subgroup : BlsKeyValidatePoint.X86_64.SubgroupStatic adx (pointBase base) (authority adx base s actual) s
  literals : SubgroupLiterals adx (subgroupBase (pointBase base)) s
  execute : ∀ p, codeAt adx base p → actual.executable p
  childParser : X86.canonical (parserBase (pointBase base)) = true
  childSubgroup : X86.canonical (subgroupBase (pointBase base)) = true
  childReject : X86.canonical (pointBase base + 414#64) = true
  childParserLink : X86.canonical (CallSite.parser.link (pointBase base)) = true

end Crypto.KzgValidateG1.X86_64

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s u : Cpu} {n : Nat}


variable {c : Invocation rom profile base s n}

structure ValidationLoad (c : Invocation rom profile base s n) : Prop where
  covered : CoversValidate rom profile base
  image : ∀ u, SameImage rom profile base s u →
    Crypto.KzgValidateG1.X86_64.ComputeChallengeImage profile.adx (validateBase base) u c.authority

variable (load : ValidationLoad c) (h : AtCall c u) (args : ValidateArgs base s u n)
include load h args

theorem validation_resources  :
    Crypto.KzgValidateG1.X86_64.Resources profile.adx (validateBase base) u c.authority := by
  have image := load.image u h.fixed
  have route := args.delegate h load.covered
  refine {
    pc := args.pc
    live := h.live
    linkValid := h.incoming_valid
    returnPC := h.link
    canonical := fun p hit => (c.readable p (route.protects p hit)).1
    read := fun p hit => (c.readable p (route.protects p (Crypto.KzgValidateG1.X86_64.readAt.protected hit))).2
    write := fun p hit => (c.writable p (route.exclusive p hit)).2
    room := h.room
    stackAlign := h.align
    inputAligned := by rw [args.input_area]; exact c.mapping.commitmentAlignment
    outputAligned := by rw [args.output_area]; exact h.ready.point_aligned
    inputValid := by rw [args.input_area]; exact c.mapping.commitmentValid
    outputValid := by rw [args.output_area]; exact h.ready.point_valid
    outputSeparate := args.stack_point h
    separated := args.apart h load.covered
    imageValid := image.imageValid
    pointValid := image.pointValid
    ownCode := image.ownCode
    pointCode := image.pointCode
    parser := image.parser
    subgroup := image.subgroup
    literals := image.literals
    execute := image.execute
    childParser := image.childParser
    childSubgroup := image.childSubgroup
    childReject := image.childReject
    childParserLink := image.childParserLink
  }

def validationCall : Crypto.KzgValidateG1.X86_64.Caller (validateBase base) :=
  ⟨profile.adx,u,c.authority,validation_resources load h args⟩

#print axioms validation_resources
end Crypto.Kzg.ComputeChallenge.X86_64
