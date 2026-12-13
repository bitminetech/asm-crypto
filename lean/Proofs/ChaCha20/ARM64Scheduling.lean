import Proofs.ChaCha20.ARM64Block
import Proofs.HMACSHA256.ARM64Scheduling

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)

set_option maxRecDepth 8192

private theorem Replay.initial_running {base : Address} {s out : Arm64.State}
    {code : List Arm64.Instr} {obs : List InstructionObservation}
    (run : Replay base s code obs out) : s.status = .Running := by
  cases run with
  | nil _ running => exact running
  | step running _ _ => exact running

def localInstruction (i : Arm64.Instr) : Bool := permittedInstruction i || decide (i = callBlock)

private theorem local_cases {i : Arm64.Instr} (allowed : localInstruction i = true) :
    permittedInstruction i = true ∨ i = callBlock := by
  simpa only [localInstruction, Bool.or_eq_true, decide_eq_true_eq] using allowed

private theorem local_preserves_permissions (i : Arm64.Instr) (allowed : localInstruction i = true)
    (s : Arm64.State) (p : Address) : (execute i s).mem.perm p = s.mem.perm p := by
  rcases local_cases allowed with ordinary | same
  · exact permitted_preserves_permissions i ordinary s p
  · subst i
    rfl

private theorem local_data_allowed (i : Arm64.Instr) (s : Arm64.State) (allowed : localInstruction i = true)
    (live : (execute i s).status = .Running) : ∀ access ∈ dataAccesses i s, access.Allowed s.mem := by
  rcases local_cases allowed with ordinary | same
  · exact permitted_accesses_allowed i s ordinary live
  · subst i
    simp [dataAccesses, callBlock]

private theorem call_projection (s : Arm64.State) :
    CPUProjection (execute callBlock s) = execute callBlock (CPUProjection s) := by
  cases s
  rfl

private theorem local_instruction_locality (footprint : Address → Prop) (i : Arm64.Instr)
    (allowed : localInstruction i = true) (s t : Arm64.State)
    (cpu : CPUProjection s = CPUProjection t) (same : SameCellsOn footprint s.mem t.mem)
    (scope : ProtectedAccesses footprint i s) (live : (execute i s).status = .Running) :
    CPUProjection (execute i s) = CPUProjection (execute i t) ∧
    SameCellsOn footprint (execute i s).mem (execute i t).mem ∧
    (execute i t).status = .Running ∧ GlobalTail (execute i s) = GlobalTail s ∧
    GlobalTail (execute i t) = GlobalTail t := by
  rcases local_cases allowed with ordinary | sameOp
  · exact permitted_projected_instruction_locality footprint i ordinary s t cpu same scope live
  · subst i
    have pair : CPUProjection (execute callBlock s) = CPUProjection (execute callBlock t) := by
      rw [call_projection, call_projection, cpu]
    have status := (congrArg Arm64.State.status pair).symm.trans live
    exact ⟨pair, same, status, rfl, rfl⟩

theorem permitted_list_is_local (code : List Arm64.Instr)
    (ordinary : code.all permittedInstruction = true) : code.all localInstruction = true := by
  apply List.all_eq_true.mpr
  intro i member
  simp only [localInstruction, List.all_eq_true.mp ordinary i member, Bool.true_or]

private theorem observation_permission {base : Address} {scope : BorrowScope} {s : Arm64.State}
    {i : Arm64.Instr} (g : ScopedPermissions scope s.mem) (allowed : localInstruction i = true)
    (fetch : (program base).fetchMem s.mem s.pc = some i)
    (running : (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = .Running) :
    CallAccess scope (observedAccessEvent (instructionObservation i s)) := by
  have executable := fetchMem_some_canExec (program base) s.mem s.pc i fetch
  have touch := local_data_allowed i s allowed running
  refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
  · rintro addr (⟨k, hk, rfl⟩ | ⟨a, present, read, k, hk, rfl⟩)
    · exact g.execute _ ((allPerm_true_iff s.mem (·.x) s.pc 4).mp executable k hk)
    · have granted := touch a present
      simp only [DataAccess.Allowed, read, Bool.false_eq_true, if_false, Arm64.Memory.canRead,
        Bool.and_eq_true] at granted
      exact g.read _ ((allPerm_true_iff s.mem (·.r) a.address a.bytes).mp granted.1 k hk)
  · rintro addr ⟨a, present, writes, k, hk, rfl⟩
    have granted := touch a present
    simp only [DataAccess.Allowed, writes, if_true] at granted
    exact g.write _ ((allPerm_true_iff s.mem (fun p => p.w && !p.x) a.address a.bytes).mp granted k hk)

theorem Replay.borrowed_accesses {base : Address} {s out : Arm64.State}
    {code : List Arm64.Instr} {obs : List InstructionObservation} (run : Replay base s code obs out)
    (allowed : code.all localInstruction = true) {scope : BorrowScope} (g : ScopedPermissions scope s.mem) :
    ∀ e ∈ obs, CallAccess scope (observedAccessEvent e) := by
  induction run with
  | nil => simp
  | @step before _ i tail _ _ fetch rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    intro e h
    rcases List.mem_cons.mp h with rfl | later
    · exact observation_permission g allowed.1 fetch rest.initial_running
    · exact ih allowed.2 (g.transport (local_preserves_permissions i allowed.1 before)) e later

/-- The environment may progress between instructions while preserving the
borrowed regions and the executing thread's architectural context. -/
inductive ScheduledExecution (base : Address) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (tick : Nat) (s : Arm64.State) : ScheduledExecution base env tick s [] s
  | step {tick : Nat} {s out : Arm64.State} {i : Arm64.Instr} {rest : List InstructionObservation}
      (allowed : localInstruction i = true)
      (running : (env.advance tick s).status = .Running)
      (fetched : (program base).fetchMem (env.advance tick s).mem (env.advance tick s).pc = some i)
      (global : GlobalTail (Arm64.execInstWithSvc Arm64.noSyscalls i (env.advance tick s)) =
        GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation i (env.advance tick s))) (env.event tick s))
      (tail : ScheduledExecution base env (tick + 1)
        (Arm64.execInstWithSvc Arm64.noSyscalls i (env.advance tick s)) rest out) :
      ScheduledExecution base env tick s (instructionObservation i (env.advance tick s) :: rest) out

theorem Replay.scheduled_with_accesses {base : Address} {s out : Arm64.State} {code : List Arm64.Instr}
    {obs : List InstructionObservation} (run : Replay base s code obs out)
    (allowed : code.all localInstruction = true) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (owned : ∀ e ∈ obs, CallAccess scope (observedAccessEvent e))
    (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, ScheduledExecution base env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing tick actual with
  | nil _ _ => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out i tail obs running fetched rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    let advanced := env.advance tick actual
    have access := owned _ List.mem_cons_self
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc advancedCPU).symm
    have nextFetch : (program base).fetchMem advanced.mem advanced.pc = some i := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses scope.protected i s := by
      intro a present j hj
      cases w : a.write
      · exact access.1 _ (.inr ⟨a, present, w, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, w, j, hj, rfl⟩)
    obtain ⟨afterCPU, afterMem, _, _, globals⟩ :=
      local_instruction_locality scope.protected i allowed.1 s advanced
        advancedCPU advancedCells protect rest.initial_running
    have nextRunning : advanced.status = .Running := (congrArg Arm64.State.status advancedCPU).symm.trans running
    have observations := observation_of_cpu_projections i s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe
    obtain ⟨result, later, regs, memory⟩ := ih allowed.2
      (fun e member => owned e (List.mem_cons_of_mem _ member)) (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step allowed.1 nextRunning nextFetch globals safe later, regs, memory⟩

theorem Replay.scheduled {base : Address} {s out : Arm64.State} {code : List Arm64.Instr}
    {obs : List InstructionObservation} (run : Replay base s code obs out)
    (allowed : code.all localInstruction = true) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (g : ScopedPermissions scope s.mem) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, ScheduledExecution base env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem :=
  run.scheduled_with_accesses allowed env (run.borrowed_accesses allowed g) tick actual cpu cells

theorem Replay.event_count {base : Address} {s out : Arm64.State}
    {code : List Arm64.Instr} {obs : List InstructionObservation}
    (run : Replay base s code obs out) : obs.length = code.length := by
  induction run with
  | nil => rfl
  | step _ _ _ ih => simp only [List.length_cons, ih]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10520000 in
theorem block_path_permitted : blockPath.all permittedInstruction = true := by decide +kernel

theorem block_native {base : Address} (s : Arm64.State) (entry : BlockEntry s)
    (pc : s.pc = base) (loaded : (program base).CodeLoaded s.mem) :
    Arm64.Steps (program base) s (runBlock s) := by
  obtain ⟨_, trace⟩ := block_replay s entry pc loaded
  exact trace.steps block_path_permitted

private theorem block_concurrent_of_replay {base : Address} {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat)
    (s serialOut : Arm64.State) (grant : ScopedPermissions scope s.mem)
    (target : ∀ i < 64, scope.protected (destination s + BitVec.ofNat 64 i))
    (obs : List InstructionObservation) (serial : Replay base s blockPath obs serialOut)
    (report : BlockResult s serialOut) :
    ∃ out, ScheduledExecution base env tick s obs out ∧
      readBytes out.mem (destination s) 64 =
        Crypto.Reference.chacha20Block (readBytes s.mem (key s) 32) (UInt32.ofBitVec (counter s))
          (readBytes s.mem (nonce s) 12) ∧
      out.sp = s.sp ∧ out.pc = s.readReg64 .lr ∧ out.status = .Running ∧
      nonvolatile out = nonvolatile s := by
  obtain ⟨out, concurrent, regs, memory⟩ :=
    serial.scheduled (permitted_list_is_local _ block_path_permitted) env grant tick s rfl (fun _ _ => rfl)
  refine ⟨out, concurrent, ?_, ?_, ?_, ?_, ?_⟩
  · trans readBytes serialOut.mem (destination s) 64
    · apply Vector.ext
      intro i hi
      have same := memory _ (target i hi)
      simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, same]
    · exact report.output
  · exact (congrArg Arm64.State.sp regs).symm.trans report.stack
  · exact (congrArg Arm64.State.pc regs).symm.trans report.returns
  · exact (congrArg Arm64.State.status regs).symm.trans report.running
  · trans nonvolatile serialOut
    · funext i
      have same := congrArg (fun t : Arm64.State => t.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))) regs.symm
      simpa only [projection_read64] using same
    · exact report.savedRegisters

theorem block_concurrent {base : Address} {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat)
    (s : Arm64.State) (entry : BlockEntry s) (pc : s.pc = base)
    (loaded : (program base).CodeLoaded s.mem) (grant : ScopedPermissions scope s.mem)
    (target : ∀ i < 64, scope.protected (destination s + BitVec.ofNat 64 i)) :
    ∃ out obs, ScheduledExecution base env tick s obs out ∧ obs.length = 1052 ∧
      (∀ e ∈ obs, CallAccess scope (observedAccessEvent e)) ∧
      readBytes out.mem (destination s) 64 =
        Crypto.Reference.chacha20Block (readBytes s.mem (key s) 32) (UInt32.ofBitVec (counter s))
          (readBytes s.mem (nonce s) 12) ∧
      out.sp = s.sp ∧ out.pc = s.readReg64 .lr ∧ out.status = .Running ∧
      nonvolatile out = nonvolatile s := by
  obtain ⟨obs, serial⟩ := block_replay s entry pc loaded
  obtain ⟨out, schedule, conclusion⟩ := block_concurrent_of_replay env tick s _ grant target obs serial (block_serial s entry)
  exact ⟨out, obs, schedule, serial.event_count.trans block_path_bound,
    serial.borrowed_accesses (permitted_list_is_local _ block_path_permitted) grant, conclusion⟩

end Crypto.ChaCha20.ARM64
