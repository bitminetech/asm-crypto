import Proofs.KzgComputeChallenge.X86HashAdmission
open private transferred wrapper_held digest_held hash_access from Proofs.KzgChallenge.X86Schedule
open private nested_slice from Proofs.KzgChallenge.X86Return
open private joined_bound from Proofs.KzgChallenge.X86Full

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event ReportedAccess ScheduledExecution)
open Crypto.X86_64.Linked (LinkedSchedule)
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

def WideHash {image : Image} {base : Val} {c : FullInvocation image base}
    (env : Crypto.X86_64.Environment outer) (tick : Nat) (s : Cpu) (trace : List Event) (out : Cpu) : Prop :=
  let addr := callTarget image base true
  if image.accelerated then
    ∃ events, Crypto.X86_64.SHA.runScheduled addr
      (Crypto.HMACSHA256.X86_64.acceleratedSHAEnvironment env) trace.length tick s = some (out, events) ∧
      trace = events.map recordSHA
  else ScheduledExecution addr env tick s trace out

-- Each segment uses the same outer borrow and resumes at the true retired-instruction index.
structure WideSchedule {image : Image} {base : Val} {c : FullInvocation image base}
    (env : Crypto.X86_64.Environment outer) (head hash edge mul tail : List Event) (out : Cpu) : Prop where
  stages : ∃ inner hashed called done,
    ∃ authority : Authority,
      LinkedSchedule (family image base) c.authority env 0 c.cpu head inner ∧
      WideHash (c := c) env head.length inner hash hashed ∧
      LinkedSchedule (family image base) c.authority env (head.length + hash.length) hashed edge called ∧
      Crypto.Kzg.FrFromDigest.X86_64.LinkedSchedule (callTarget image base false) authority env
        (head.length + hash.length + edge.length) called mul done ∧
      LinkedSchedule (family image base) c.authority env (head.length + hash.length + edge.length + mul.length)
        done tail out

def WideExecution {image : Image} {base : Val} {c : FullInvocation image base}
    (env : Crypto.X86_64.Environment outer) (events : List Event) (out : Cpu) : Prop :=
  ∃ head sha edge body tail, WideSchedule (c := c) env head sha edge body tail out ∧ events = head ++ sha ++ edge ++ body ++ tail

private theorem wide_hash {image : Image} {base : Val} {c : FullInvocation image base}
    {a b : Cpu} {trace : List Event} (wide : Delegated outer (scope image base c.cpu)) (env : Crypto.X86_64.Environment outer)
    (run : HashRun c.toInvocation a b trace) (tick : Nat) (m : Mem)
    (same : KeepsBorrowed outer a.mem.read m.read) :
    ∃ final, WideHash (c := c) env tick {a with mem := m} trace {b with mem := final} ∧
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

theorem compose_wide {image : Image} {base : Val} {c : FullInvocation image base} (wide : Delegated outer (scope image base c.cpu))
    (env : Crypto.X86_64.Environment outer)
    {head sha edge body tail : List Event} {ready shaEntry hashed before out : Cpu}
    (h : HashPath c.toInvocation head sha ready shaEntry hashed)
    {callee : Digest.ChildInvocation (callTarget image base false)}
    (d : DigestPath c h callee edge body before)
    (f : Finish c before out tail) :
    ∃ actual, WideSchedule (c := c) env head sha edge body tail actual ∧ Result c actual ∧
      (∀ p, outer.protected p → ¬(scope image base c.cpu).exclusive p → actual.mem.read p = c.cpu.mem.read p) ∧
      ∀ e ∈ head ++ sha ++ edge ++ body ++ tail, CallAccess outer (eventAccess e) := by
  have start := h.entry.borrowed_accesses c.grants
  have move := d.linked.borrowed_accesses c.grants
  have child := d.native.linked.borrowed_accesses d.authority
  have leave := f.path.borrowed_accesses c.grants
  obtain ⟨afterHead, headRun, headEq⟩ := h.entry.scheduled env (extend c.grants wide)
    (fun r j hit => wide.protects _ (wrapper_held c r j hit))
    0 c.cpu.mem (KeepsBorrowed.refl _ _)
  obtain ⟨afterSHA, shaRun, shaEq, middle⟩ := wide_hash (c := c) wide env h.hashRun head.length afterHead headEq
  obtain ⟨afterEdge, edgeRun, edgeEq⟩ := d.linked.scheduled env (extend c.grants wide)
    (fun r j hit => wide.protects _ (wrapper_held c r j hit))
    (head.length + sha.length) afterSHA shaEq
  obtain ⟨afterChild, childRun, childEq⟩ := d.native.linked.scheduled env (extend d.authority wide)
    (fun r j hit => wide.protects _ (digest_held c r j hit))
    (head.length + sha.length + edge.length) afterEdge edgeEq
  rw [← d.outputState] at childRun childEq
  obtain ⟨afterTail, tailRun, tailEq⟩ := f.path.scheduled env (extend c.grants wide)
    (fun r j hit => wide.protects _ (wrapper_held c r j hit))
    (head.length + sha.length + edge.length + body.length) afterChild childEq
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at headRun
  refine ⟨_, ⟨_, _, _, _, callee.serialAuthority, headRun, shaRun, edgeRun, childRun, tailRun⟩, transferred (fun p hit => tailEq p (wide.protects p hit)) f.result, ?_, ?_⟩
  · intro p hit away
    have noStack : ¬(ownedStack c.cpu).Contains p := fun inside => away ⟨_,by simp [exclusiveRegions],inside⟩
    have valid := c.valid (ownedStack c.cpu) (List.mem_append_right _ (by simp [exclusiveRegions]))
    have before := d.frame p (fun inside => away ⟨_,by simp [exclusiveRegions],inside⟩)
      (fun inside => noStack (regionSlice_inside _ _ _ valid (by change _ ≤ 568;decide) p
        (nested_slice c.cpu ▸ inside))) (fun inside => away ⟨_,by simp [exclusiveRegions],inside⟩)
    exact (tailEq p hit).trans ((f.path.keeps_unwritable p (fun w => away (c.grants.write p w))).trans
      (before.trans (framed_frame c.toInvocation p noStack)))
  intro e seen
  simp only [List.mem_append] at seen
  rcases seen with ((((h | h) | h) | h) | h)
  · exact wide.widen (start _ h)
  · exact middle _ h
  · exact wide.widen (move _ h)
  · exact wide.widen (child _ h)
  · exact wide.widen (leave _ h)

theorem wide_call {image : Image} {base : Val} (c : FullInvocation image base) (wide : Delegated outer (scope image base c.cpu))
    (env : Crypto.X86_64.Environment outer) :
    ∃ out events, Trace c events ∧ WideExecution (c := c) env events out ∧ events.length ≤ stepBound ∧ Result c out ∧
      (∀ p, outer.protected p → ¬(scope image base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p) ∧
      ∀ e ∈ events, CallAccess outer (eventAccess e) := by
  obtain ⟨head, sha, ready, inner, hashed, hash⟩ := runs_hash c.toInvocation
  obtain ⟨call, edge, body, before, digest⟩ := runs_digest c hash
  obtain ⟨serial, tail, returned⟩ := finish digest
  obtain ⟨actual, scheduled, result, keep, allowed⟩ := compose_wide wide env hash digest returned
  have countHead : head.length = 131153 := by
    obtain ⟨_, work, shape⟩ := hash.shape
    rw [shape]
    simp only [List.length_append, work.length, event_count]
    rfl
  have countEdge : edge.length = 3 := by
    rw [digest.shape]
    simp only [List.length_append, event_count]
    rfl
  have hashCount := hash.hashRun.steps
  have costs : hashSteps image ≤ max hardwareSteps (Crypto.X86_64.callSteps 131152) := by
    unfold hashSteps
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  have bound : (head ++ sha ++ edge ++ body ++ tail).length ≤ stepBound := by
    simp only [List.length_append, countHead, hashCount, countEdge, digest.native.steps, returned.count]
    exact joined_bound _ _ _ costs
  exact ⟨actual, _, ⟨head, sha, edge, body, tail, ready, inner, hashed, before, serial, hash, call, digest,
    returned, rfl⟩, ⟨head, sha, edge, body, tail, scheduled, rfl⟩, bound, result, keep, allowed⟩

#print axioms wide_call

end Crypto.Kzg.Challenge.X86_64
