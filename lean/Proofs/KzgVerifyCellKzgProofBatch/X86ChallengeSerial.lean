import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestConnect
open private extend wide_hash from Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestConnect
open private wrapper_held digest_held transferred hash_access from Proofs.KzgCellChallenge.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.Challenge.X86_64 (word_frame)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event ReportedAccess ScheduledExecution)
open Crypto.X86_64.Linked (LinkedSchedule LinkedReplay)
open Crypto.HMACSHA256.X86_64 (authorized_event)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256 (regionSlice_inside)

variable {outer : BorrowScope}


set_option maxHeartbeats 5000000 in
theorem scheduleAt {image : Image} {base : Val} {c : FullInvocation image base}
    (wide : Delegated outer c.toInvocation.scope) (ctx : WideStart c outer)
    {initial hashEdge sha edge body tail : List Event} {ready shaEntry hashed before out : Cpu}
    (prior : LinkedReplay (family image base) c.authority c.cpu initial ready)
    (h : NativeHashLinked c.toInvocation ready shaEntry hashed hashEdge sha)
    {callee : Digest.ChildInvocation (callTarget image base false)}
    (d : DigestPath c h callee edge body before)
    (f : Finish c before out tail) :
    ∃ mem, WideSchedule ctx (initial ++ hashEdge) sha edge body tail {out with mem := mem} ∧
      KeepsBorrowed outer out.mem.read mem.read ∧
      ∀ e ∈ (initial ++ hashEdge) ++ sha ++ edge ++ body ++ tail, CallAccess outer (eventAccess e) := by
  let head := initial ++ hashEdge
  have prefixPath := prior.append h.branch
  have start := prefixPath.borrowed_accesses c.grants
  have move := d.linked.borrowed_accesses c.grants
  have child := d.native.linked.borrowed_accesses d.authority
  have leave := f.path.borrowed_accesses c.grants
  obtain ⟨afterHead, headRun, headEq⟩ := prefixPath.scheduled ctx.env (extend c.grants wide)
    (fun r j hit => wide.protects _ (wrapper_held c r j hit))
    ctx.tick ctx.mem ctx.agree
  obtain ⟨afterSHA, shaRun, shaEq, middle⟩ := wide_hash (c := c) wide ctx.env h.path (ctx.tick + head.length) afterHead headEq
  obtain ⟨afterEdge, edgeRun, edgeEq⟩ := d.linked.scheduled ctx.env (extend c.grants wide)
    (fun r j hit => wide.protects _ (wrapper_held c r j hit))
    (ctx.tick + head.length + sha.length) afterSHA shaEq
  obtain ⟨afterChild, childRun, childEq⟩ := d.native.linked.scheduled ctx.env (extend d.authority wide)
    (fun r j hit => wide.protects _ (digest_held c r j hit))
    (ctx.tick + head.length + sha.length + edge.length) afterEdge edgeEq
  rw [← d.outputState] at childRun childEq
  obtain ⟨afterTail, tailRun, tailEq⟩ := f.path.scheduled ctx.env (extend c.grants wide)
    (fun r j hit => wide.protects _ (wrapper_held c r j hit))
    (ctx.tick + head.length + sha.length + edge.length + body.length) afterChild childEq
  refine ⟨afterTail, ⟨_, _, _, _, callee.serialAuthority, headRun, shaRun, edgeRun, childRun, tailRun⟩,
    tailEq, ?_⟩
  intro e seen
  simp only [List.mem_append] at seen
  rcases seen with ((((h | h) | h) | h) | h)
  · exact wide.widen (start _ (List.mem_append.mpr h))
  · exact middle _ h
  · exact wide.widen (move _ h)
  · exact wide.widen (child _ h)
  · exact wide.widen (leave _ h)


structure SerialCall {image : Image} {base : Val} (c : FullInvocation image base)
    (events : List Event) (out : Cpu) : Prop where
  path : ∃ initial ready hashEdge shaEntry sha hashed edge body before tail,
    LinkedReplay (family image base) c.authority c.cpu initial ready ∧
    ∃ (h : NativeHashLinked c.toInvocation ready shaEntry hashed hashEdge sha)
      (callee : Digest.ChildInvocation (callTarget image base false)),
    DigestPath c h callee edge body before ∧ Finish c before out tail ∧
    events = (initial ++ hashEdge) ++ sha ++ edge ++ body ++ tail

theorem SerialCall.schedule {image : Image} {base : Val} {c : FullInvocation image base}
    {events : List Event} {out : Cpu} (run : SerialCall c events out)
    (wide : Delegated outer c.toInvocation.scope) (ctx : WideStart c outer) :
    ∃ mem, WideExecution ctx events {out with mem := mem} ∧
      KeepsBorrowed outer out.mem.read mem.read ∧ ∀ e ∈ events, CallAccess outer (eventAccess e) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,prior,h,_,d,f,rfl⟩ := run.path
  obtain ⟨m,path,same,access⟩ := scheduleAt wide ctx prior h d f
  exact ⟨m,⟨_,_,_,_,_,path,rfl⟩,same,access⟩

#print axioms scheduleAt
#print axioms SerialCall.schedule
end Crypto.Kzg.CellChallenge.X86_64
