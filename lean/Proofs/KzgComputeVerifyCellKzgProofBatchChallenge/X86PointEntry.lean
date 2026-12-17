import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.PointItem
import Proofs.KzgComputeChallenge.X86Admission

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open Crypto.X86_64 (byteView)
open Crypto.Baseline (Address Region Authority)
open Crypto.KzgValidateG1.X86_64
open Crypto.Kzg.ComputeChallenge (Delegated stack_child)
open Crypto.BlsG1Uncompress.X86_64 (callerLink)

structure PointEntry (b : Buffers) (q : Request) (x : PointItem q)
    (stk : Region) (fixed : Region → Prop) (base : Address) (adx : Bool) (auth : Authority) (s : X86.Cpu) : Prop where
  ready : b.Ready q
  raw : b.Payload q (byteView s.mem)
  pc : s.rip = base
  image : ComputeChallengeImage adx base s auth
  input : s.regs.get .rdi = (x.input b).base
  point : s.regs.get .rsi = b.point.base
  room : 2568 ≤ (s.regs.get .rsp).toNat
  align : (s.regs.get .rsp).toNat % 16 = 8
  link : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  frame : ∀ p, (Crypto.KzgValidateG1.X86_64.workStack s).Contains p → stk.Contains p
  covered : ∀ p, (scopeAt adx base s).shared p → ¬(Crypto.BlsG1Uncompress.X86_64.callerInput s).Contains p →
    ¬(callerLink s).Contains p → ∃ r, fixed r ∧ r.Contains p
  live : s.ms = none
  ret : ∀ p, (callerLink s).Contains p → stk.Contains p
  incoming_valid : (callerLink s).Valid
  retApart : (workStack s).Disjoint (callerLink s)
  readable : ∀ p, (ownership b stk fixed).protected p → X86.canonical p = true ∧ auth.readable p
  writable : ∀ p, (ownership b stk fixed).exclusive p → X86.canonical p = true ∧ auth.writable p

namespace PointEntry
variable {b : Buffers} {q : Request} {x : PointItem q} {stk : Region}
    {fixed : Region → Prop} {base : Address} {adx : Bool} {auth : Authority} {s : X86.Cpu}
    (h : PointEntry b q x stk fixed base adx auth s) (space : Allocation b q stk fixed)

include h

theorem input_area : Crypto.BlsG1Uncompress.X86_64.callerInput s = x.input b := by
  change (⟨s.regs.get .rdi,48⟩ : Region) = _
  rw [h.input]
  cases x <;> rfl

theorem output_area : output s = b.point := by
  change (⟨s.regs.get .rsi,144⟩ : Region) = _
  rw [h.point]
  rfl

theorem key_shared (p : Address) (hit : (Crypto.BlsG1Uncompress.X86_64.callerInput s).Contains p) :
    (ownership b stk fixed).shared p :=
  .inl (x.shared h.ready.toValid p (h.input_area ▸ hit))

theorem point_inside (p : Address) (hit : (output s).Contains p) : b.scratch.Contains p :=
  (h.ready.temporary (r := b.point) (.inl rfl)).inside p (h.output_area ▸ hit)

theorem classify (p : Address) (hit : (scopeAt adx base s).shared p) :
    (ownership b stk fixed).shared p ∨ (callerLink s).Contains p := by
  by_cases input : (Crypto.BlsG1Uncompress.X86_64.callerInput s).Contains p
  · exact .inl (h.key_shared p input)
  by_cases link : (callerLink s).Contains p
  · exact .inr link
  exact .inl (.inr (h.covered p hit input link))

theorem grants : Delegated (ownership b stk fixed) (scopeAt adx base s) := by
  constructor
  · intro p hit
    rcases h.classify p hit with ext|slot
    · exact .inl ext
    · exact .inr (.inl (h.ret p slot))
  · rintro p (st|out)
    · exact .inl (h.frame p st)
    · exact .inr (.inl (h.point_inside p out))

include space

theorem stack_point : (Crypto.KzgValidateG1.X86_64.workStack s).Disjoint (output s) :=
  Crypto.HMACSHA256.disjoint_subsets space.stackStorage h.frame h.point_inside

theorem apart (p : Address) (owned : (scopeAt adx base s).exclusive p) : ¬(scopeAt adx base s).shared p := by
  intro hit
  rcases h.classify p hit with ext|slot
  · exact space.apart p ext (h.grants.exclusive p owned)
  rcases owned with st|out
  · exact h.retApart p ⟨st,slot⟩
  · exact space.stackStorage p ⟨h.ret p slot,h.point_inside p out⟩

theorem validation_resources  :
    Crypto.KzgValidateG1.X86_64.Resources adx base s auth := by
  have image := h.image
  have route := h.grants
  refine {
    pc := h.pc
    live := h.live
    linkValid := h.incoming_valid
    returnPC := h.link
    canonical := fun p hit => (h.readable p (route.protects p hit)).1
    read := fun p hit => (h.readable p (route.protects p (Crypto.KzgValidateG1.X86_64.readAt.protected hit))).2
    write := fun p hit => (h.writable p (route.exclusive p hit)).2
    room := h.room
    stackAlign := h.align
    inputAligned := by rw [h.input_area]; exact x.align h.ready.toValid
    outputAligned := by rw [h.output_area]; exact (h.ready.temporary (.inl rfl)).aligned
    inputValid := by rw [h.input_area]; exact x.valid h.ready.toValid
    outputValid := by rw [h.output_area]; exact (h.ready.temporary (.inl rfl)).valid
    outputSeparate := h.stack_point space
    separated := h.apart space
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

def validationCall : Crypto.KzgValidateG1.X86_64.Caller base :=
  ⟨adx,s,auth,h.validation_resources space⟩

#print axioms validation_resources
#print axioms validationCall
end PointEntry
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
