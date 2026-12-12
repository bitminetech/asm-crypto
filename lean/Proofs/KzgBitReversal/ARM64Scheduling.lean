import Models.ARM64CallFrame
import Proofs.KzgBitReversal.ARM64Native
import Proofs.HMACSHA256.ARM64Scheduling

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)
open Crypto.Poly1305.ARM64 (Replay localInstruction local_permissions local_accesses local_interleaving)

def allowedInstruction (i : Arm64.Instr) : Bool :=
  localInstruction i || decide (i = variableShift)

theorem allowed_cases {i : Arm64.Instr} (allowed : allowedInstruction i = true) :
    localInstruction i = true ∨ i = variableShift := by
  simpa only [allowedInstruction, Bool.or_eq_true, decide_eq_true_eq] using allowed

theorem allowed_permissions (i : Arm64.Instr) (allowed : allowedInstruction i = true)
    (s : Arm64.State) (p : Address) : (execute i s).mem.perm p = s.mem.perm p := by
  rcases allowed_cases allowed with ordinary | rfl
  · exact local_permissions i ordinary s p
  · change (runDecoded [variableShift] s).mem.perm p = _
    rw [shift_effect]
    rfl

theorem allowed_accesses (i : Arm64.Instr) (s : Arm64.State) (allowed : allowedInstruction i = true)
    (running : (execute i s).status = .Running) :
    ∀ access ∈ dataAccesses i s, access.Allowed s.mem := by
  rcases allowed_cases allowed with ordinary | rfl
  · exact local_accesses i s ordinary running
  · rw [shift_no_data]
    simp

theorem allowed_interleaving (footprint : Address → Prop) (i : Arm64.Instr)
    (allowed : allowedInstruction i = true) (s t : Arm64.State)
    (cpu : CPUProjection s = CPUProjection t) (same : SameCellsOn footprint s.mem t.mem)
    (scope : ProtectedAccesses footprint i s) (live : (execute i s).status = .Running) :
    CPUProjection (execute i s) = CPUProjection (execute i t) ∧
    SameCellsOn footprint (execute i s).mem (execute i t).mem ∧
    GlobalTail (execute i t) = GlobalTail t := by
  rcases allowed_cases allowed with ordinary | rfl
  · exact local_interleaving footprint i ordinary s t cpu same scope live
  · have projected (u : Arm64.State) :
        CPUProjection (runDecoded [variableShift] u) =
          runDecoded [variableShift] (CPUProjection u) := by
      rw [shift_effect, shift_effect]
      cases u
      rfl
    change CPUProjection (runDecoded [variableShift] s) = CPUProjection (runDecoded [variableShift] t) ∧
      SameCellsOn footprint (runDecoded [variableShift] s).mem (runDecoded [variableShift] t).mem ∧
      GlobalTail (runDecoded [variableShift] t) = GlobalTail t
    refine ⟨?_, ?_, shift_globals t⟩
    · rw [projected, projected, cpu]
    · rw [shift_effect, shift_effect]
      exact same

/-- The ordinary ARM64 transfer proof with the local variable shift admitted as well. -/
private theorem observation_permission {image : Arm64.Program} {scope : BorrowScope} {s : Arm64.State}
    {i : Arm64.Instr} (g : ScopedPermissions scope s.mem) (allowed : allowedInstruction i = true)
    (fetch : image.fetchMem s.mem s.pc = some i)
    (running : (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = .Running) :
    CallAccess scope (observedAccessEvent (instructionObservation i s)) := by
  have executable := fetchMem_some_canExec image s.mem s.pc i fetch
  have touch := allowed_accesses i s allowed running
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

theorem borrowed_accesses {image : Arm64.Program} {s out : Arm64.State}
    {code : List Arm64.Instr} {obs : List InstructionObservation} (run : Replay image s code obs out)
    (allowed : code.all allowedInstruction = true) {scope : BorrowScope} (g : ScopedPermissions scope s.mem) :
    ∀ e ∈ obs, CallAccess scope (observedAccessEvent e) := by
  induction run with
  | nil => simp
  | @step before _ i tail _ _ _ fetch rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    intro e h
    rcases List.mem_cons.mp h with rfl | later
    · exact observation_permission g allowed.1 fetch rest.running
    · exact ih allowed.2 (g.transport (allowed_permissions i allowed.1 before)) e later

/-- The environment may progress between instructions while preserving the
borrowed regions and the executing thread's architectural context. -/
inductive ScheduledExecution (image : Arm64.Program) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (tick : Nat) (s : Arm64.State) : ScheduledExecution image env tick s [] s
  | step {tick : Nat} {s out : Arm64.State} {i : Arm64.Instr} {rest : List InstructionObservation}
      (allowed : allowedInstruction i = true)
      (running : (env.advance tick s).status = .Running)
      (fetched : image.fetchMem (env.advance tick s).mem (env.advance tick s).pc = some i)
      (global : GlobalTail (Arm64.execInstWithSvc Arm64.noSyscalls i (env.advance tick s)) =
        GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation i (env.advance tick s))) (env.event tick s))
      (tail : ScheduledExecution image env (tick + 1)
        (Arm64.execInstWithSvc Arm64.noSyscalls i (env.advance tick s)) rest out) :
      ScheduledExecution image env tick s (instructionObservation i (env.advance tick s) :: rest) out

theorem replay_scheduled {image : Arm64.Program} {s out : Arm64.State} {code : List Arm64.Instr}
    {obs : List InstructionObservation} (run : Replay image s code obs out)
    (allowed : code.all allowedInstruction = true) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (owned : ∀ e ∈ obs, CallAccess scope (observedAccessEvent e)) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, ScheduledExecution image env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing tick actual with
  | nil _ _ => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out i tail obs running _ fetched rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    let advanced := env.advance tick actual
    have access := owned _ List.mem_cons_self
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc advancedCPU).symm
    have nextFetch : image.fetchMem advanced.mem advanced.pc = some i := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses scope.protected i s := by
      intro a present j hj
      cases w : a.write
      · exact access.1 _ (.inr ⟨a, present, w, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, w, j, hj, rfl⟩)
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      allowed_interleaving scope.protected i allowed.1 s advanced
        advancedCPU advancedCells protect rest.running
    have nextRunning : advanced.status = .Running := (congrArg Arm64.State.status advancedCPU).symm.trans running
    have observations := observation_of_cpu_projections i s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe
    obtain ⟨result, later, regs, memory⟩ := ih allowed.2
      (fun e h => owned e (List.mem_cons_of_mem _ h)) (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step allowed.1 nextRunning nextFetch globals safe later, regs, memory⟩

/-- Scalar retirement extends the upstream CPU with its arbitrary incoming FPCR.
    The environment changes memory through the CPU projection only. -/
inductive FramedExecution (image : Arm64.Program) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Crypto.ARM64.CallFrame.State → List InstructionObservation →
      Crypto.ARM64.CallFrame.State → Prop where
  | nil (tick : Nat) (s : Crypto.ARM64.CallFrame.State) : FramedExecution image env tick s [] s
  | step {tick : Nat} {s out : Crypto.ARM64.CallFrame.State} {i : Arm64.Instr}
      {rest : List InstructionObservation}
      (scalar : allowedInstruction i = true)
      (running : (env.advance tick s.cpu).status = .Running)
      (fetched : image.fetchMem (env.advance tick s.cpu).mem (env.advance tick s.cpu).pc = some i)
      (global : GlobalTail (Arm64.execInstWithSvc Arm64.noSyscalls i (env.advance tick s.cpu)) =
        GlobalTail (env.advance tick s.cpu))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation i (env.advance tick s.cpu)))
        (env.event tick s.cpu))
      (tail : FramedExecution image env (tick + 1)
        ⟨Arm64.execInstWithSvc Arm64.noSyscalls i (env.advance tick s.cpu), s.fpcr⟩ rest out) :
      FramedExecution image env tick s (instructionObservation i (env.advance tick s.cpu) :: rest) out

theorem ScheduledExecution.withFPCR {image : Arm64.Program} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s out : Arm64.State}
    {events : List InstructionObservation} (run : ScheduledExecution image env tick s events out)
    (fpcr : BitVec 32) : FramedExecution image env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step scalar running fetched global safe _ ih => exact .step scalar running fetched global safe ih

theorem FramedExecution.preservesFPCR {image : Arm64.Program} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat}
    {s out : Crypto.ARM64.CallFrame.State} {events : List InstructionObservation}
    (run : FramedExecution image env tick s events out) : out.fpcr = s.fpcr := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact ih

end Crypto.KzgBitReversal.ARM64
