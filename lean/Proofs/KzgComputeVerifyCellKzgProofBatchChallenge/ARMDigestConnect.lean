import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestOuter
open private final_result from Proofs.KzgCellChallenge.ARMFull

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp12Mul.ARM64 (view restore_linked_path)
open Crypto.HMACSHA256 (regionSlice_inside)

variable {image : Image} {base : Word} {c : Invocation image base}

open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.ComputeCells.ARM64 (linked_readable linked_permissions Holds Readable)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read restricted_write)

variable {outer : BorrowScope}

theorem wide_head (c : Invocation image base)
    (wide : Delegated outer c.scope) (origin : State) (start : State) (registers : CPUProjection origin = CPUProjection start)
    (agree : SameCellsOn outer.protected origin.mem start.mem)
    (seen : framed c.cpu = view c.scope origin)
    (loadedSha : (text image base .sha).CodeLoaded origin.mem)
    (env : BorrowEnvironment outer (fun _ => True)) (fpcr : BitVec 32) (tick : Nat) :
    ∃ transcript hashed head sha serial actual, HashPath c transcript hashed head sha ∧
      hashed = view c.scope serial ∧
      (∀ p, ¬c.scope.exclusive p → serial.mem.cells p = origin.mem.cells p) ∧
      Started image base env tick fpcr start head sha actual ∧
      CPUProjection serial = CPUProjection actual ∧
      SameCellsOn outer.protected serial.mem actual.mem ∧
      ∀ e ∈ head ++ sha, CallAccess outer (observedAccessEvent e) := by
  obtain ⟨before, head, path, ready, loaded, headTrace⟩ := build_transcript c
  obtain ⟨setup, called, setupTrace⟩ := wrapper_call .hash before ready.pc loaded ready.running
  have code := path.keeps_code (framed_loaded c .sha)
  have init := path.append called
  cases speed : image.fast with
  | false =>
    have resources := hash_resources ready speed code
    have atEntry : (CallSite.hash.entry image base before).pc = shaBase image base := rfl
    have live : (CallSite.hash.entry image base before).status = .Running := ready.running
    have work : TranscriptOutput (CallSite.hash.entry image base before).mem
        ((CallSite.hash.entry image base before).readReg64 .x0) c.args := by
      rw [(hash_regs ready).1]
      exact ready.bytes
    obtain ⟨hashed, events, result⟩ := hash_body c.args _ _ atEntry live c.geometry.shaLength work resources
    have value := Crypto.Kzg.Challenge.ARM64.digest_from_memory _ _ _ result.digest
    rw [(hash_regs ready).2.1] at value
    have pathSha := sha_in_linked_image speed result
    have ran := HashRun.scalar (c := c) speed pathSha result
    have joined := init.append pathSha
    have access := joined.borrowed_accesses (framed_permissions c)
    obtain ⟨serial, lifted, same, frame⟩ := restore_linked_path joined origin seen
    obtain ⟨actual, scheduled, cpu, cells⟩ := lifted.scheduled_owned env (fun e h => wide.widen (access e h)) tick start registers agree
    refine ⟨before, hashed, head ++ setup, events, serial, actual,
      ⟨ready, init, by rw [headTrace, setupTrace], ran, ran.result ready init, value⟩,
      same, frame, ?_, cpu, cells, fun e h => wide.widen (access e h)⟩
    simpa only [Started, speed, Bool.false_eq_true, if_false] using lift_schedule scheduled fpcr
  | true =>
    obtain ⟨entry, entered, projected, untouched⟩ := restore_linked_path init origin seen
    have res := real_resources (c := c) (fast_resources ready speed code) projected
      (by simpa only [text, speed, if_true] using entered.keeps_code loadedSha)
    obtain ⟨final, trace, ran⟩ := Accelerated.invoke res
    have observed := HashRun.sha (c := c) speed projected res ran
    have access := init.borrowed_accesses (framed_permissions c)
    obtain ⟨initial, first, regs, mem⟩ := entered.scheduled_owned env (fun e h => wide.widen (access e h)) tick start registers agree
    obtain ⟨actual, scheduled, cpu, cells, allowed⟩ :=
      Accelerated.schedule ran.hash env (fun p hit => wide.protects p (ran.held p hit))
        (fun p hit => wide.exclusive p (ran.owned p hit)) (tick + (head ++ setup).length) initial regs mem
    refine ⟨before, view c.scope final, head ++ setup, trace.map Crypto.ARM64.SHA.Event.observation,
      final, actual, ⟨ready, init, by rw [headTrace, setupTrace], observed, observed.result ready init,
        (Crypto.Kzg.Challenge.ARM64.real_digest _ _ _).trans ran.digest⟩, rfl, ?_, ?_, cpu, cells, ?_⟩
    · intro p outside
      have stackAway : ¬(Accelerated.nested c.cpu.sp).Contains p := fun hit => outside
        (res.stackBorrow p (regionSlice_inside _ _ _ (Crypto.HMACSHA256.stackRegion_valid _ _ res.available)
          (by change _ ≤ 512; decide) _ hit))
      have digestAway : ¬(c.args.digest (c.cpu.readReg64 .x2)).Contains p := fun hit => outside
        (res.workBorrow p (digest_inside res.workValid p hit))
      exact (ran.frame p stackAway digestAway).trans (untouched p outside)
    · simp only [Started, speed, if_true, List.length_map]
      refine ⟨initial, trace, lift_schedule first fpcr, ?_, rfl⟩
      simp only [Crypto.ARM64.SHA.runScheduledFramed, scheduled, Option.map_some]
    · intro e hit
      rcases List.mem_append.mp hit with early | hash
      · exact wide.widen (access e early)
      · obtain ⟨event, member, rfl⟩ := List.mem_map.mp hash
        exact allowed event member

private theorem prior_rights {c : Invocation image base} {source copied hashed serial actual : State}
    {head sha : List InstructionObservation} (hash : HashPath c copied hashed head sha)
    (seen : hashed = view c.scope serial)
    (off : ∀ p, ¬c.scope.exclusive p → serial.mem.cells p = source.mem.cells p)
    (memory : SameCellsOn outer.protected serial.mem actual.mem)
    (p : Address) (hit : outer.protected p) :
    Readable actual.mem source.mem p ∧ actual.mem.perm p = source.mem.perm p ∨
      actual.mem.canRead p 1 = true ∧ actual.mem.canWrite p 1 = true := by
  have same := (memory p hit).symm
  by_cases owns : c.scope.exclusive p
  · right
    have read := hash.call.readable p (.inr owns)
    have write := hash.call.write p owns
    rw [seen,Crypto.BlsFp12Mul.ARM64.view_mem] at read write
    have held : ∀ i < 1, c.scope.exclusive (p + BitVec.ofNat 64 i) := by
      intro i hi
      have zero : i = 0 := by omega
      subst i
      simpa using owns
    rw [restricted_read (fun i hi => Or.inr (held i hi))] at read
    rw [restricted_write held] at write
    exact ⟨Readable.same same read,by simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,
      Arm64.Memory.perm,same] using write⟩
  · left
    have equal := same.trans (off p owns)
    exact ⟨Readable.same equal,by simp only [Arm64.Memory.perm,equal]⟩

#print axioms wide_head
namespace Qualified
open Crypto.HMACSHA256.ARM64 (decodedEvents restoreCode)
open Crypto.BlsFp12Mul.ARM64 (view_scoped)
def Enough.WideExecution (c : Enough image base) (env : BorrowEnvironment outer (fun _ => True)) (fpcr : BitVec 32)
    (events : List InstructionObservation) (out : Crypto.ARM64.CallFrame.State) : Prop :=
  ∃ first head sha tail middle, events = c.head ++ ((head ++ sha) ++ tail) ∧
    FramedSchedule (programs image base) env modelStep (modelEnvironment env)
      0 ⟨c.cpu, fpcr⟩ c.head ⟨first, fpcr⟩ ∧
    Started image (base + 64#64) env c.head.length fpcr first head sha middle ∧
    FramedSchedule (programs image base) env modelStep (modelEnvironment env)
      (c.head.length + head.length + sha.length) ⟨middle, fpcr⟩ tail out

set_option maxHeartbeats 3200000 in
theorem Enough.execute_wide (c : Enough image base) (wide : Delegated outer c.body.scope)
    (env : BorrowEnvironment outer (fun _ => True)) (fpcr : BitVec 32) :
    ∃ out events, Trace c.body events ∧ c.WideExecution env fpcr (c.head ++ events) ⟨out, fpcr⟩ ∧
      (c.head ++ events).length ≤ c.bound ∧ c.Result out ∧
      (∀ p, outer.protected p → ¬c.body.scope.exclusive p → out.mem.cells p = c.cpu.mem.cells p) ∧
      (∀ p, outer.protected p → Readable out.mem c.cpu.mem p) ∧
      (∀ p, outer.exclusive p → c.cpu.mem.canWrite p 1 = true → out.mem.canWrite p 1 = true) ∧
      ∀ e ∈ c.head ++ events, CallAccess outer (observedAccessEvent e) := by
  have seen : c.start = view c.body.scope c.cpu := by rw [c.borrow]; rfl
  have gate := c.front.linked
  have grants := view_scoped c.body.scope c.cpu.mem
  have access : ∀ e ∈ c.head, CallAccess c.body.scope (observedAccessEvent e) := by
    have g : Crypto.HMACSHA256.ARM64.ScopedPermissions c.body.scope c.start.mem := by
      rw [seen]; exact grants
    exact gate.borrowed_accesses g
  obtain ⟨origin, entered, proj, initialFrame⟩ := restore_linked_path gate c.cpu seen
  obtain ⟨first, gateRun, reg0, mem0⟩ := entered.scheduled_owned env (fun e h => wide.widen (access e h)) 0 c.cpu rfl (fun _ _ => rfl)
  have accepted : framed c.body.cpu = view c.body.scope origin := c.passed.trans proj
  obtain ⟨transcript, hashed, head, sha, serialHash, liveHash, hash, visible, outsideHash,
    start, regs, memory, headAccess⟩ := wide_head c.body wide origin first reg0 mem0 accepted
      (entered.keeps_code (c.load .sha)) env fpcr c.head.length
  obtain ⟨before, args, digest, returned⟩ := wrapper_runs_digest hash
  obtain ⟨small, path, result⟩ := finish_run returned
  have tailAccess := path.borrowed_accesses hash.call.rights
  obtain ⟨serial, ran, exactView, outsideTail⟩ := restore_linked_path path serialHash visible
  obtain ⟨out, scheduled, cpu, cells⟩ := ran.scheduled_owned env (fun e h => wide.widen (tailAccess e h))
    (c.head.length + head.length + sha.length) liveHash regs memory
  have cpu' : CPUProjection small = CPUProjection (view c.body.scope out) := by
    rw [exactView]; exact cpu
  have cells' : SameCellsOn c.body.scope.protected small.mem (view c.body.scope out).mem := by
    rw [exactView]
    intro p hp
    exact congrArg (Option.map fun (perm, byte) =>
      (Crypto.BlsFp6Mul.RISCV64.restrictPerm c.body.scope p perm, byte)) (cells p (wide.protects p hp))
  have final := final_result c (transport_result cpu' cells' result) (fun p held outside =>
    (cells p (wide.protects p held)).symm.trans ((outsideTail p outside).trans
      ((outsideHash p outside).trans (initialFrame p outside))))
  refine ⟨out, (((head ++ sha) ++ args) ++ digest) ++ decodedEvents (restoreCode 96#64) before,
    ⟨transcript, hashed, before, head, sha, args, digest, hash, returned, rfl⟩,
    ⟨first, head, sha, _, liveHash, ?_, lift_schedule gateRun fpcr, start, lift_schedule scheduled fpcr⟩,
    ?_, final, ?_, ?_, ?_, ?_⟩
  · simp only [List.append_assoc]
  · rw [List.length_append, Enough.head, initial_count]
    exact Nat.add_le_add_left (whole_trace_count returned) _
  · intro p hit outside
    exact (cells p hit).symm.trans ((outsideTail p outside).trans
      ((outsideHash p outside).trans (initialFrame p outside)))
  · intro p hit read
    have h : Holds env p := fun i v => (env.cells i v trivial p hit).symm
    apply linked_readable scheduled h
    rcases prior_rights (outer := outer) (source := c.cpu) hash visible
        (fun p away => (outsideHash p away).trans (initialFrame p away)) memory p hit with basic|owned
    · exact basic.1 read
    · exact owned.1
  · intro p hit write
    have h : Holds env p := fun i v => (env.cells i v trivial p (.inr hit)).symm
    have keep := linked_permissions scheduled h
    rcases prior_rights (outer := outer) (source := c.cpu) hash visible
        (fun p away => (outsideHash p away).trans (initialFrame p away)) memory p (.inr hit) with basic|owned
    · simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,keep,basic.2] using write
    · simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,keep] using owned.2
  · intro e hit
    rcases List.mem_append.mp hit with early | later
    · exact wide.widen (access e early)
    rw [List.append_assoc (head ++ sha ++ args), List.append_assoc (head ++ sha)] at later
    rcases List.mem_append.mp later with startEvent | tailEvent
    · exact headAccess e startEvent
    · rw [← List.append_assoc] at tailEvent
      exact wide.widen (tailAccess e tailEvent)

#print axioms Enough.execute_wide
end Qualified
end Crypto.Kzg.CellChallenge.ARM64
