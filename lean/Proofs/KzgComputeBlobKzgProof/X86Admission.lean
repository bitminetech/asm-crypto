import Proofs.KzgComputeChallenge.X86Admission
import Proofs.KzgComputeBlobKzgProof.X86ValidateSpace

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s u : Cpu} {n : Nat}


variable {c : Invocation rom profile base s n}

structure ValidationLoad (c : Invocation rom profile base s n) : Prop where
  alignment : (buffers s n).z.toNat % 8 = 0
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
    room := by
      have enough := c.enough
      rw [h.stack,localStack,BitVec.toNat_sub_of_le (by change 64 ≤ (s.regs.get .rsp).toNat;omega)]
      change 2568 ≤ (s.regs.get .rsp).toNat - 64
      omega
    stackAlign := h.align
    inputAligned := by rw [args.input_area]; exact load.alignment
    outputAligned := by rw [args.output_area]; exact h.ready.point_aligned
    inputValid := by rw [args.input_area]; exact c.mapping.encoded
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
end Crypto.Kzg.ComputeBlobKzgProof.X86_64
