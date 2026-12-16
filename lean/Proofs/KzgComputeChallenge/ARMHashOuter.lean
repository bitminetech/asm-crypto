import Proofs.KzgComputeChallenge.ARMHashAdmission
open private transport_full from Proofs.KzgChallenge.ARMFull

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Crypto.Kzg.Challenge.ARM64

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

theorem outer_head {copied hashed : State} {head sha : List InstructionObservation}
    (init : LinkedExecution (text image base) c.cpu head (hashEntry image base copied))
    (run : HashRun c copied head hashed sha) (wide : Delegated outer (scope image base c.cpu))
    (env : BorrowEnvironment outer (fun _ => True)) (fpcr : BitVec 32) :
    let sc := scope image base c.cpu
    ∃ serial actual, hashed = view sc serial ∧
      (∀ p, ¬sc.exclusive p → serial.mem.cells p = c.original.mem.cells p) ∧
      Started image base env fpcr c.original head sha actual ∧
      CPUProjection serial = CPUProjection actual ∧ SameCellsOn outer.protected serial.mem actual.mem ∧
      ∀ e ∈ head ++ sha, CallAccess outer (observedAccessEvent e) := by
  cases run with
  | scalar slow path result =>
    have joined := init.append path
    have access := joined.borrowed_accesses c.authority
    obtain ⟨serial, lifted, same, frame⟩ := restore_linked_path joined c.original c.projected
    obtain ⟨actual, scheduled, cpu, cells⟩ := lifted.scheduled_owned env (fun e hit => wide.widen (access e hit)) 0 c.original rfl (fun _ _ => rfl)
    refine ⟨serial, actual, same, frame, ?_, cpu, cells, fun e hit => wide.widen (access e hit)⟩
    simpa only [Started, slow, Bool.false_eq_true, if_false] using lift_schedule scheduled fpcr
  | @sha entry final trace fast entered untouched projected res ran =>
    have access := init.borrowed_accesses c.authority
    obtain ⟨before, start, regs, mem⟩ := entered.scheduled_owned env (fun e hit => wide.widen (access e hit)) 0 c.original rfl (fun _ _ => rfl)
    obtain ⟨actual, scheduled, cpu, cells, allowed⟩ :=
      Accelerated.schedule ran.hash env (fun p hit => wide.protects p (ran.held p hit))
        (fun p hit => wide.exclusive p (ran.owned p hit)) head.length before regs mem
    refine ⟨final, actual, rfl, ?_, ?_, cpu, cells, ?_⟩
    · intro p outside
      have stackAway : ¬(Accelerated.nested c.cpu.sp).Contains p := fun hit => outside
        (res.stackBorrow p (regionSlice_inside _ _ _ (Crypto.HMACSHA256.stackRegion_valid _ _ res.available)
          (by change _ ≤ 512; decide) _ hit))
      have digestAway : ¬(hashOutput (scratchData c.cpu)).Contains p := fun hit => outside
        (res.workBorrow p (regionSlice_inside _ _ _ res.workValid (by change _ ≤ 131232; decide) _ hit))
      exact (ran.frame p stackAway digestAway).trans (untouched p outside)
    · simp only [Started, fast, if_true, List.length_map]
      refine ⟨before, trace, lift_schedule start fpcr, ?_, rfl⟩
      simp only [Crypto.ARM64.SHA.runScheduledFramed, scheduled, Option.map_some]
    · intro e hit
      rcases List.mem_append.mp hit with early | hash
      · exact wide.widen (access e early)
      · obtain ⟨event, member, rfl⟩ := List.mem_map.mp hash
        exact allowed event member


private theorem prior_rights {c : Full image base} {copied hashed serial actual : State}
    {head sha : List InstructionObservation} (hash : HashPath c.project copied hashed head sha)
    (wide : Delegated outer (scope image base c.cpu))
    (seen : hashed = view (scope image base c.cpu) serial)
    (off : ∀ p, ¬(scope image base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p)
    (memory : SameCellsOn outer.protected serial.mem actual.mem)
    (p : Address) (hit : outer.protected p) :
    Readable actual.mem c.cpu.mem p ∧ actual.mem.perm p = c.cpu.mem.perm p ∨
      actual.mem.canRead p 1 = true ∧ actual.mem.canWrite p 1 = true := by
  have same := (memory p hit).symm
  by_cases owns : (scope image base c.cpu).exclusive p
  · right
    have read := hash.result.readable p (.inr owns)
    have write := hash.result.write p owns
    rw [seen,Crypto.BlsFp12Mul.ARM64.view_mem] at read write
    have held : ∀ i < 1, (scope image base c.cpu).exclusive (p + BitVec.ofNat 64 i) := by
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

set_option maxHeartbeats 2200000 in
theorem Full.outer_execute (c : Full image base) (wide : Delegated outer (scope image base c.cpu))
    (env : BorrowEnvironment outer (fun _ => True))
    (fpcr : BitVec 32) :
    ∃ out events, Trace c.project events ∧
      FullSchedule image base env fpcr c.cpu events ⟨out, fpcr⟩ ∧
      events.length ≤ fullBound image base c.cpu ∧ Full.Result c out ∧
      (∀ p, outer.protected p → ¬(scope image base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p) ∧
      (∀ p, outer.protected p → Readable out.mem c.cpu.mem p) ∧
      (∀ p, outer.exclusive p → c.cpu.mem.canWrite p 1 = true → out.mem.canWrite p 1 = true) ∧
      ∀ e ∈ events, CallAccess outer (observedAccessEvent e) := by
  obtain ⟨copied, hashed, head, sha, hash⟩ := wrapper_runs_hash c.project
  obtain ⟨before, args, digest, returned⟩ := wrapper_runs_digest hash
  obtain ⟨small, path, bound, result⟩ := finish_run returned
  obtain ⟨serialHash, liveHash, seen, outsideHash, start, regs, memory, headAccess⟩ :=
    outer_head hash.prepare hash.hash wide env fpcr
  have tailAccess := path.borrowed_accesses hash.result.rights
  obtain ⟨serial, ran, exactView, frame⟩ :=
    restore_linked_path (scope := scope image base c.cpu) path serialHash seen
  have original : Full.Result c serial := by
    rw [exactView] at result
    refine ⟨result.success, ?_, result.returned, result.live,
      ⟨result.abi.nonvolatile, result.abi.stack, result.abi.vectors, result.abi.scalar,
       result.abi.fpsr, result.abi.threadPointer⟩, ?_⟩
    · have bytes := result.value
      simp only [Crypto.BlsFp12Mul.ARM64.view_mem, Digest.readLimbs_view] at bytes
      exact bytes
    · intro p held outside
      exact (frame p outside).trans (outsideHash p outside)
  obtain ⟨out, scheduled, cpu, cells⟩ := ran.scheduled_owned env (fun e hit => wide.widen (tailAccess e hit))
    (head.length + sha.length) liveHash regs memory
  refine ⟨out, _, ⟨copied, hashed, before, head, sha, args, digest, hash, returned, rfl⟩,
    ⟨head, sha, (args ++ digest) ++ returnEvents before, liveHash, ?_, start,
      Crypto.Kzg.FrPow.ARM64.lift_schedule scheduled fpcr⟩,
    bound, transport_full cpu (fun p hit => cells p (wide.protects p hit)) original, ?_, ?_, ?_, ?_⟩
  · simp only [List.append_assoc]
  · intro p hit away
    exact (cells p hit).symm.trans ((frame p away).trans (outsideHash p away))
  · intro p hit read
    have h : Holds env p := fun i v => (env.cells i v trivial p hit).symm
    exact  Crypto.Kzg.ComputeCells.ARM64.linked_readable scheduled h (by
      rcases prior_rights hash wide seen outsideHash memory p hit with basic|owned
      · exact basic.1 read
      · exact owned.1)
  · intro p hit write
    have h : Holds env p := fun i v => (env.cells i v trivial p (.inr hit)).symm
    have keep := linked_permissions scheduled h
    rcases prior_rights hash wide seen outsideHash memory p (.inr hit) with basic|owned
    · simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,keep,basic.2] using write
    · simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,keep] using owned.2
  · intro e member
    rw [List.append_assoc (head ++ sha ++ args), List.append_assoc (head ++ sha)] at member
    rcases List.mem_append.mp member with early | late
    · exact headAccess e early
    · rw [← List.append_assoc] at late
      exact wide.widen (tailAccess e late)

#print axioms Full.outer_execute
end Crypto.Kzg.Challenge.ARM64
