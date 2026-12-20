import Proofs.KzgVerifyBlobKzgProof.X86Point

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64

open Crypto.KzgValidateG1.X86_64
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

structure PointSite (adx : Bool) (base : Val) (s : Cpu) (actual : Authority) : Prop where
  stackAlign : (s.regs.get .rsp).toNat % 16 = 8
  ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  imageValid : (imageRegion adx base).Valid
  pointValid : (BlsKeyValidatePoint.X86_64.imageRegion adx (pointBase base) (.inl ())).Valid
  ownCode : loaded (KzgValidateG1.X86_64.bytes adx) base s
  pointCode : loaded (BlsKeyValidatePoint.X86_64.bytes adx) (pointBase base) s
  parser : CallerImage adx (parserBase (pointBase base)) s
  subgroup : BlsKeyValidatePoint.X86_64.SubgroupStatic adx (pointBase base) (authority adx base s actual) s
  literals : SubgroupLiterals adx (subgroupBase (pointBase base)) s
  separated : ∀ p, (scopeAt adx base s).exclusive p → ¬(scopeAt adx base s).shared p
  canonical : ∀ p, (scopeAt adx base s).protected p → X86.canonical p = true
  read : ∀ p, readAt adx base s p → actual.readable p
  write : ∀ p, (scopeAt adx base s).exclusive p → actual.writable p
  execute : ∀ p, codeAt adx base p → actual.executable p
  childParser : X86.canonical (parserBase (pointBase base)) = true
  childSubgroup : X86.canonical (subgroupBase (pointBase base)) = true
  childReject : X86.canonical (pointBase base + 414#64) = true
  childParserLink : X86.canonical (CallSite.parser.link (pointBase base)) = true

end Crypto.Kzg.VerifyBlobKzgProof.X86_64

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages


open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (callPC returnPC delta target call callPush)


theorem Launched.point_resources (p : Entry l v base fast auth a)
    (h : Launched l v base fast a s c) (q : c.point) (g : PointSite fast (target c fast base) s auth) :
    KzgValidateG1.X86_64.Resources fast (target c fast base) s auth := by
  have worker := p.inputs.valid.worker h.step.room
  exact {
    pc := h.pc
    live := h.live
    room := h.point_room p
    stackAlign := g.stackAlign
    outputValid := by rw [h.point_output q];exact worker.slot _
    outputAligned := by rw [h.point_output q,VerifyImpl.Layout.at_slot];exact worker.aligned _
    inputValid := by rw [h.point_input q];exact p.inputs.valid.input _
    inputAligned := by rw [h.point_input q];exact p.inputs.valid.aligned _
    linkValid := by change (⟨s.regs.get .rsp,8⟩ : Region).Valid; rw [h.sp]; exact VerifyImpl.return_valid p.inputs.room
    returnPC := g.ret
    imageValid := g.imageValid
    pointValid := g.pointValid
    ownCode := g.ownCode
    pointCode := g.pointCode
    parser := g.parser
    subgroup := g.subgroup
    literals := g.literals
    separated := g.separated
    outputSeparate := h.point_away p q
    canonical := g.canonical
    read := g.read
    write := g.write
    execute := g.execute
    childParser := g.childParser
    childSubgroup := g.childSubgroup
    childReject := g.childReject
    childParserLink := g.childParserLink
  }

#print axioms Launched.point_resources

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
