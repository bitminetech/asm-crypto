import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestOuter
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

private theorem extend {sc : BorrowScope} {auth : Authority} (h : ScopedAuthority sc auth)
    (d : Delegated outer sc) : ScopedAuthority outer auth :=
  ⟨fun p hit => d.protects p (h.read p hit),fun p hit => d.exclusive p (h.write p hit),
    fun p hit => d.protects p (h.exec p hit)⟩

def WideHash (image : Image) (base : Val)
    (env : Crypto.X86_64.Environment outer) (tick : Nat) (s : Cpu) (trace : List Event) (out : Cpu) : Prop :=
  let addr := callTarget image base true
  if image.accelerated then
    ∃ events, Crypto.X86_64.SHA.runScheduled addr
      (Crypto.HMACSHA256.X86_64.acceleratedSHAEnvironment env) trace.length tick s = some (out, events) ∧
      trace = events.map recordSHA
  else ScheduledExecution addr env tick s trace out

structure WideStart {image : Image} {base : Val} (c : FullInvocation image base) (outer : BorrowScope) where
  env : Crypto.X86_64.Environment outer
  tick : Nat
  mem : Mem
  agree : KeepsBorrowed outer c.cpu.mem.read mem.read

structure WideSchedule {image : Image} {base : Val} {c : FullInvocation image base}
    (start : WideStart c outer) (head hash edge mul tail : List Event) (out : Cpu) : Prop where
  stages : ∃ inner hashed called done,
    ∃ authority : Authority,
      LinkedSchedule (family image base) c.authority start.env start.tick {c.cpu with mem := start.mem} head inner ∧
      WideHash image base start.env (start.tick + head.length) inner hash hashed ∧
      LinkedSchedule (family image base) c.authority start.env (start.tick + head.length + hash.length) hashed edge called ∧
      Crypto.Kzg.FrFromDigest.X86_64.LinkedSchedule (callTarget image base false) authority start.env
        (start.tick + head.length + hash.length + edge.length) called mul done ∧
      LinkedSchedule (family image base) c.authority start.env (start.tick + head.length + hash.length + edge.length + mul.length)
        done tail out

def WideExecution {image : Image} {base : Val} {c : FullInvocation image base}
    (env : WideStart c outer) (events : List Event) (out : Cpu) : Prop :=
  ∃ head sha edge body tail, WideSchedule env head sha edge body tail out ∧ events = head ++ sha ++ edge ++ body ++ tail

private theorem wide_hash {image : Image} {base : Val} {c : FullInvocation image base}
    {a b : Cpu} {trace : List Event} (wide : Delegated outer c.toInvocation.scope) (env : Crypto.X86_64.Environment outer)
    (run : HashRun c.toInvocation a b trace) (tick : Nat) (m : Mem)
    (same : KeepsBorrowed outer a.mem.read m.read) :
    ∃ final, WideHash image base env tick {a with mem := m} trace {b with mem := final} ∧
      KeepsBorrowed outer b.mem.read final.read ∧
      ∀ e ∈ trace, CallAccess outer (eventAccess e) := by
  cases run with
  | scalar slow ran =>
    have access := fun e seen => wide.widen (hash_access (c := c) ran e seen)
    obtain ⟨final, path, frame⟩ := ran.execution.schedule env access tick m same
    exact ⟨final, by simpa only [WideHash, slow, Bool.false_eq_true, if_false] using path, frame, access⟩
  | sha fast ran holds stores =>
    obtain ⟨final, path, frame, access⟩ := Accelerated.schedule ran env (fun p hit => wide.protects p (holds p hit))
      (fun p hit => wide.exclusive p (stores p hit)) tick m same
    refine ⟨final, ?_, frame, ?_⟩
    · simp only [WideHash, fast, if_true, List.length_map]
      exact ⟨_, path, rfl⟩
    · intro e member
      obtain ⟨event, seen, rfl⟩ := List.mem_map.mp member
      exact access event seen

set_option maxHeartbeats 5000000 in
theorem compose_wide {image : Image} {base : Val} {c : FullInvocation image base}
    (wide : Delegated outer c.toInvocation.scope) (ctx : WideStart c outer)
    {initial hashEdge sha edge body tail : List Event} {ready shaEntry hashed before out : Cpu}
    (prior : LinkedReplay (family image base) c.authority c.cpu initial ready)
    (h : NativeHashLinked c.toInvocation ready shaEntry hashed hashEdge sha)
    {callee : Digest.ChildInvocation (callTarget image base false)}
    (d : DigestPath c h callee edge body before)
    (f : Finish c before out tail) :
    ∃ actual, WideSchedule ctx (initial ++ hashEdge) sha edge body tail actual ∧ Result c actual ∧
      (∀ p, outer.protected p → ¬c.toInvocation.scope.exclusive p → actual.mem.read p = c.cpu.mem.read p) ∧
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
  refine ⟨_, ⟨_, _, _, _, callee.serialAuthority, headRun, shaRun, edgeRun, childRun, tailRun⟩, transferred (fun p hit => tailEq p (wide.protects p hit)) f.result, ?_, ?_⟩
  · intro p hit away
    have noStack : ¬(frame c.cpu).Contains p := fun k => away ⟨_,by simp [exclusive],k⟩
    have before := d.frame p (fun k => away ⟨_,by simp [exclusive],k⟩)
      (fun k => noStack (nested_inside c.toInvocation p k))
      (fun k => away ⟨_,by simp [exclusive,resultRegion],k⟩)
    exact (tailEq p hit).trans ((f.path.keeps_unwritable p (fun w => away (c.grants.write p w))).trans
      (before.trans (framed_safe c.toInvocation p noStack)))
  intro e seen
  simp only [List.mem_append] at seen
  rcases seen with ((((h | h) | h) | h) | h)
  · exact wide.widen (start _ (List.mem_append.mpr h))
  · exact middle _ h
  · exact wide.widen (move _ h)
  · exact wide.widen (child _ h)
  · exact wide.widen (leave _ h)

theorem wide_call {image : Image} {base : Val} (c : FullInvocation image base)
    (wide : Delegated outer c.toInvocation.scope) (env : WideStart c outer) :
    ∃ out events, Trace c events ∧ WideExecution env events out ∧ events.length ≤ stepBound image c.args ∧ Result c out ∧
      (∀ p, outer.protected p → ¬c.toInvocation.scope.exclusive p → out.mem.read p = c.cpu.mem.read p) ∧
      ∀ e ∈ events, CallAccess outer (eventAccess e) := by
  obtain ⟨ready, head, preparation, built, workspace⟩ := reconstruct_transcript c.toInvocation
  obtain ⟨inner, hashed, shEdge, sha, hash⟩ := linked_hash built preparation
  obtain ⟨call, edge, body, before, digest⟩ := runs_digest c hash
  obtain ⟨serial, tail, returned⟩ := finish preparation digest
  obtain ⟨actual, scheduled, result, keeps, allowed⟩ := compose_wide wide env preparation hash digest returned
  have countHead : shEdge.length = 4 := by
    rw [hash.shape]
    simp only [List.length_append, events_count]
    rfl
  have countEdge : edge.length = 3 := by
    rw [digest.shape]
    simp only [List.length_append, events_count]
    rfl
  have bound : ((head ++ shEdge) ++ sha ++ edge ++ body ++ tail).length ≤ stepBound image c.args := by
    simp only [List.length_append, countHead, hash.path.steps, countEdge, digest.native.steps, returned.count]
    have room := workspace_count workspace
    unfold stepBound
    omega
  exact ⟨actual, _, ⟨head, shEdge, sha, edge, body, tail, ready, inner, hashed, before, serial, hash, call,
      workspace, built, digest, returned, rfl⟩,
    ⟨head ++ shEdge, sha, edge, body, tail, scheduled, rfl⟩, bound, result, keeps, allowed⟩


#print axioms wide_call
namespace Guard
variable {base : Val} {image : Image}

def Enough.WideExecution (c : Enough image base) (env : Crypto.X86_64.Environment outer) (events : List Event) (out : Cpu) : Prop :=
  ∃ (m : Mem) (eq : KeepsBorrowed outer c.body.cpu.mem.read m.read) (tail : List Event),
    LinkedSchedule (prefixFamily base) c.authority env 0 c.cpu c.head {c.body.cpu with mem := m} ∧
    X86_64.WideExecution (c := c.body) ⟨env, c.head.length, m, eq⟩ tail out ∧ events = c.head ++ tail

theorem Enough.execute_wide (c : Enough image base) (wide : Delegated outer c.scope)
    (env : Crypto.X86_64.Environment outer) :
    ∃ out tail, Trace c.body tail ∧ c.WideExecution env (c.head ++ tail) out ∧
      (c.head ++ tail).length ≤ 13 + stepBound image c.args ∧ c.Result out ∧
      (∀ p, outer.protected p → ¬c.scope.exclusive p → out.mem.read p = c.cpu.mem.read p) ∧
      ∀ e ∈ c.head ++ tail, CallAccess outer (eventAccess e) := by
  have rights : c.toEntry.Rights outer := ⟨extend c.body.grants wide,
    fun i hi => wide.protects _ (c.body.grants.exec _ (c.text.code i hi).2)⟩
  obtain ⟨m, run, eq, access⟩ := c.toEntry.schedule rights env c.prefix.1
  obtain ⟨out, tail, trace, ran, bound, res, keeps, footprint⟩ :=
    wide_call c.body wide ⟨env, c.head.length, m, eq⟩
  refine ⟨out, tail, trace, ⟨m, eq, tail, run, ran, rfl⟩, ?_, result (c := c) res, ?_, ?_⟩
  · rw [List.length_append, c.prefix.2]
    exact Nat.add_le_add_left bound _
  · intro p hit away
    exact (keeps p hit away).trans (congrArg (fun m : Mem => m.read p) c.ready.memory)
  · intro e he
    exact (List.mem_append.mp he).elim (access e) (footprint e)

#print axioms Enough.execute_wide
end Guard
end Crypto.Kzg.CellChallenge.X86_64
