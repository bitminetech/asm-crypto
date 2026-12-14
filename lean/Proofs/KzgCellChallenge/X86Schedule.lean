import Proofs.KzgCellChallenge.X86Finish

set_option autoImplicit false
set_option maxRecDepth 8192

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

abbrev FullInvocation.Environment {image : Image} {base : Val} (c : FullInvocation image base) :=
  c.toInvocation.Environment

def ScheduledHash {image : Image} {base : Val} {c : FullInvocation image base}
    (env : c.Environment) (tick : Nat) (s : Cpu) (trace : List Event) (out : Cpu) : Prop :=
  let addr := callTarget image base true
  if image.accelerated then
    ∃ events, Crypto.X86_64.SHA.runScheduled addr
      (Crypto.HMACSHA256.X86_64.acceleratedSHAEnvironment env) trace.length tick s = some (out, events) ∧
      trace = events.map recordSHA
  else ScheduledExecution addr env tick s trace out

structure FullInvocation.Start {image : Image} {base : Val} (c : FullInvocation image base) where
  env : c.Environment
  tick : Nat
  mem : Mem
  agree : KeepsBorrowed c.toInvocation.scope c.cpu.mem.read mem.read

-- Each segment uses the same outer borrow and resumes at the true retired-instruction index.
structure Scheduled {image : Image} {base : Val} {c : FullInvocation image base}
    (start : c.Start) (head hash edge mul tail : List Event) (out : Cpu) : Prop where
  stages : ∃ inner hashed called done,
    ∃ authority : Authority,
      LinkedSchedule (family image base) c.authority start.env start.tick {c.cpu with mem := start.mem} head inner ∧
      ScheduledHash (c := c) start.env (start.tick + head.length) inner hash hashed ∧
      LinkedSchedule (family image base) c.authority start.env (start.tick + head.length + hash.length) hashed edge called ∧
      Crypto.Kzg.FrFromDigest.X86_64.LinkedSchedule (callTarget image base false) authority start.env
        (start.tick + head.length + hash.length + edge.length) called mul done ∧
      LinkedSchedule (family image base) c.authority start.env (start.tick + head.length + hash.length + edge.length + mul.length)
        done tail out

private theorem wrapper_held {image : Image} {base : Val} (c : FullInvocation image base)
    (r : Unit) (i : Nat) (j : i < byteLength ((family image base).bytes r)) :
    c.toInvocation.scope.protected ((family image base).address r + BitVec.ofNat 64 i) := by
  have mem : codeRegion image base ∈ shared c.request (codeRegions image base c.cpu) := by simp [shared, codeRegions, executableRegions]
  exact .inl ⟨_, mem, caller_region_contains_offset _ (c.geometry.valid _ (List.mem_append_left _ mem)) i j⟩

private theorem digest_held {image : Image} {base : Val} (c : FullInvocation image base)
    (r : Crypto.Kzg.FrFromDigest.X86_64.Image) (i : Nat) (j : i < byteLength r.bytes) :
    c.toInvocation.scope.protected (r.address (callTarget image base false) + BitVec.ofNat 64 i) := by
  let addr := callTarget image base false
  cases r
  · let region := Crypto.Kzg.FrFromDigest.X86_64.codeRegion addr
    have m : region ∈ shared c.request (codeRegions image base c.cpu) := by simp [region, addr, shared, codeRegions, executableRegions, callTarget]
    exact .inl ⟨_, m, caller_region_contains_offset _ (c.geometry.valid _ (List.mem_append_left _ m)) i j⟩
  · let region := Crypto.Kzg.FrFromDigest.X86_64.multiplyCodeRegion addr
    have m : region ∈ shared c.request (codeRegions image base c.cpu) := by simp [region, addr, shared, codeRegions, executableRegions, callTarget]
    exact .inl ⟨_, m, caller_region_contains_offset _ (c.geometry.valid _ (List.mem_append_left _ m)) i j⟩

private theorem transferred {image : Image} {base : Val} {c : FullInvocation image base}
    {serial : Cpu} {m : Mem} (same : KeepsBorrowed c.toInvocation.scope serial.mem.read m.read)
    (r : Result c serial) : Result c {serial with mem := m} := by
  have mem : resultRegion c.cpu ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [exclusive, resultRegion]
  have valid := c.geometry.valid _ (List.mem_append_right _ mem)
  have word (i : Nat) (fits : i + 8 ≤ 32) :
      m.readSize .q ((resultRegion c.cpu).base + BitVec.ofNat 64 i) =
        serial.mem.readSize .q ((resultRegion c.cpu).base + BitVec.ofNat 64 i) := by
    apply word_frame
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (same _ (.inr ⟨_, mem, caller_region_contains_offset _ valid _ (by change i + j < 32; omega)⟩))
  have output : readLimbs m (resultRegion c.cpu).base = readLimbs serial.mem (resultRegion c.cpu).base := by
    have low := word 0 (by decide)
    simp only [BitVec.add_zero] at low
    unfold readLimbs
    simp only [← Crypto.X86_64.byteView_read64]
    rw [low, word 8 (by decide), word 16 (by decide), word 24 (by decide)]
  refine ⟨r.success, ?_, r.returned, r.stack, r.live, r.saved, r.platform, ?_⟩
  · change toLE 32 (readLimbs m (resultRegion c.cpu).base).value = _
    rw [output]
    exact r.value
  · intro p held outside
    exact (same p held).trans (r.frame p held outside)

def eventAccess (e : Event) : AccessEvent := ReportedAccess e.1 e.2.1 e.2.2

private theorem hash_access {image : Image} {base : Val} {c : FullInvocation image base}
    {a : Cpu} {b : Cpu} {trace : List Event}
    (sha : Crypto.X86_64.NativeSerial (callTarget image base true) a b c.args.sha (c.args.input 0).bytes c.authority trace) :
    ∀ e ∈ trace, CallAccess c.toInvocation.scope (eventAccess e) := by
  intro e i
  exact authorized_event c.grants
    (fun p located => (sha.fetch _ ⟨e, i, located⟩).1)
    (fun a used p located => (sha.data _ i a used p located).2)

private theorem schedule_hash {image : Image} {base : Val} {c : FullInvocation image base}
    {a b : Cpu} {trace : List Event} (env : c.Environment)
    (run : HashRun c.toInvocation a b trace) (tick : Nat) (m : Mem)
    (same : KeepsBorrowed c.toInvocation.scope a.mem.read m.read) :
    ∃ final, ScheduledHash (c := c) env tick {a with mem := m} trace {b with mem := final} ∧
      KeepsBorrowed c.toInvocation.scope b.mem.read final.read ∧
      ∀ e ∈ trace, CallAccess c.toInvocation.scope (eventAccess e) := by
  cases run with
  | scalar slow ran =>
    have access := hash_access (c := c) ran
    obtain ⟨final, path, frame⟩ := ran.execution.schedule env access tick m same
    exact ⟨final, by simpa only [ScheduledHash, slow, Bool.false_eq_true, if_false] using path, frame, access⟩
  | sha fast ran holds stores =>
    obtain ⟨final, path, frame, access⟩ := Accelerated.schedule ran env holds stores tick m same
    refine ⟨final, ?_, frame, ?_⟩
    · simp only [ScheduledHash, fast, if_true, List.length_map]
      exact ⟨_, path, rfl⟩
    · intro e member
      obtain ⟨event, seen, rfl⟩ := List.mem_map.mp member
      exact access event seen

set_option maxHeartbeats 5000000 in
theorem compose_schedule {image : Image} {base : Val} {c : FullInvocation image base} (ctx : c.Start)
    {initial hashEdge sha edge body tail : List Event} {ready shaEntry hashed before out : Cpu}
    (prior : LinkedReplay (family image base) c.authority c.cpu initial ready)
    (h : NativeHashLinked c.toInvocation ready shaEntry hashed hashEdge sha)
    {callee : Digest.ChildInvocation (callTarget image base false)}
    (d : DigestPath c h callee edge body before)
    (f : Finish c before out tail) :
    ∃ actual, Scheduled ctx (initial ++ hashEdge) sha edge body tail actual ∧ Result c actual ∧
      ∀ e ∈ (initial ++ hashEdge) ++ sha ++ edge ++ body ++ tail, CallAccess c.toInvocation.scope (eventAccess e) := by
  let head := initial ++ hashEdge
  have prefixPath := prior.append h.branch
  have start := prefixPath.borrowed_accesses c.grants
  have move := d.linked.borrowed_accesses c.grants
  have child := d.native.linked.borrowed_accesses d.authority
  have leave := f.path.borrowed_accesses c.grants
  obtain ⟨afterHead, headRun, headEq⟩ := prefixPath.scheduled ctx.env c.grants (wrapper_held c)
    ctx.tick ctx.mem ctx.agree
  obtain ⟨afterSHA, shaRun, shaEq, middle⟩ := schedule_hash (c := c) ctx.env h.path (ctx.tick + head.length) afterHead headEq
  obtain ⟨afterEdge, edgeRun, edgeEq⟩ := d.linked.scheduled ctx.env c.grants (wrapper_held c)
    (ctx.tick + head.length + sha.length) afterSHA shaEq
  obtain ⟨afterChild, childRun, childEq⟩ := d.native.linked.scheduled ctx.env d.authority (digest_held c)
    (ctx.tick + head.length + sha.length + edge.length) afterEdge edgeEq
  rw [← d.outputState] at childRun childEq
  obtain ⟨afterTail, tailRun, tailEq⟩ := f.path.scheduled ctx.env c.grants (wrapper_held c)
    (ctx.tick + head.length + sha.length + edge.length + body.length) afterChild childEq
  refine ⟨_, ⟨_, _, _, _, callee.serialAuthority, headRun, shaRun, edgeRun, childRun, tailRun⟩, transferred tailEq f.result, ?_⟩
  intro e seen
  simp only [List.mem_append] at seen
  rcases seen with ((((h | h) | h) | h) | h)
  · exact start _ (List.mem_append.mpr h)
  · exact middle _ h
  · exact move _ h
  · exact child _ h
  · exact leave _ h

end Crypto.Kzg.CellChallenge.X86_64
