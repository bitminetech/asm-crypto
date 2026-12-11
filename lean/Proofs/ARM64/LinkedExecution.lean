import Proofs.Poly1305.ARM64Linked

namespace Crypto.ARM64.Linked

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay localInstruction local_codeLoaded local_permissions local_accesses local_interleaving)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)

abbrev Word := BitVec 64
variable {Image : Type}

structure PureOperation (op : Arm64.Instr) : Prop where
  noAccess : ∀ s, dataAccesses op s = []
  keepsMemory : ∀ s, (execute op s).mem = s.mem
  projects : ∀ s, CPUProjection (execute op s) = execute op (CPUProjection s)
  keepsPlatform : ∀ s, GlobalTail (execute op s) = GlobalTail s

theorem test_bit_step (width : Arm64.RegWidth) (nonzero : Bool) (source : Arm64.Reg)
    (bit : Nat) (offset : Word) (s : Arm64.State) :
    execute (.tbz width nonzero source bit offset) s =
      if (s.readReg64 source).getLsbD bit == nonzero then s.setPC (s.pc + offset) else s.advancePC := rfl

theorem PureOperation.testBit (width : Arm64.RegWidth) (nonzero : Bool) (source : Arm64.Reg)
    (bit : Nat) (offset : Word) : PureOperation (.tbz width nonzero source bit offset) where
  noAccess := by intro s; simp [dataAccesses]
  keepsMemory := by intro s; rw [test_bit_step]; split <;> rfl
  projects := by
    intro s
    rw [test_bit_step, test_bit_step, projection_read64, projection_pc]
    split <;> cases s <;> rfl
  keepsPlatform := by intro s; rw [test_bit_step]; split <;> cases s <;> rfl

theorem PureOperation.variableShiftRight64 (destination source count : Arm64.Reg) :
    PureOperation (.dataProc2 .W64 .LSRV destination source count) where
  noAccess := by intro s; simp [dataAccesses]
  keepsMemory := by intro s; cases destination <;> rfl
  projects := by intro s; cases s; cases destination <;> rfl
  keepsPlatform := by intro s; cases s; cases destination <;> rfl

inductive Operation : Arm64.Instr → Prop where
  | localStep {op} (allowed : localInstruction op = true) : Operation op
  | call (displacement : Word) : Operation (.bl displacement)
  | pure {op} (effect : PureOperation op) : Operation op

inductive LinkedExecution (imageAt : Image → Arm64.Program) : Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (s : Arm64.State) (running : s.status = .Running) : LinkedExecution imageAt s [] s
  | step {s out : Arm64.State} {op : Arm64.Instr} {routine : Image} {events : List InstructionObservation}
      (allowed : Operation op) (running : s.status = .Running)
      (site : (imageAt routine).fetch s.pc = some op)
      (fetched : (imageAt routine).fetchMem s.mem s.pc = some op)
      (rest : LinkedExecution imageAt (execute op s) events out) :
      LinkedExecution imageAt s (instructionObservation op s :: events) out

theorem LinkedExecution.append {imageAt : Image → Arm64.Program} {s t out : Arm64.State} {first last : List InstructionObservation}
    (one : LinkedExecution imageAt s first t) (other : LinkedExecution imageAt t last out) :
    LinkedExecution imageAt s (first ++ last) out := by
  induction one with
  | nil => exact other
  | step allowed running site fetched _ ih => exact .step allowed running site fetched (ih other)

theorem LinkedExecution.first_running {imageAt : Image → Arm64.Program} {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution imageAt s events t) : s.status = .Running := by
  cases run <;> assumption

theorem LinkedExecution.keeps_code {imageAt : Image → Arm64.Program} {s t : Arm64.State}
    {events : List InstructionObservation} (run : LinkedExecution imageAt s events t)
    {image : Arm64.Program} (loaded : image.CodeLoaded s.mem) : image.CodeLoaded t.mem := by
  induction run with
  | nil => exact loaded
  | @step before _ op _ _ form _ _ _ _ ih =>
    apply ih
    cases form with
    | localStep allowed => exact local_codeLoaded _ allowed before loaded
    | call => exact loaded
    | pure effect => simpa only [effect.keepsMemory] using loaded

theorem replay_linked {imageAt : Image → Arm64.Program} {routine : Image} {s t : Arm64.State} {ops : List Arm64.Instr}
    {visited : List InstructionObservation} (run : Replay (imageAt routine) s ops visited t)
    (allowed : ops.all localInstruction = true) : LinkedExecution imageAt s visited t := by
  induction run with
  | nil s live => exact .nil _ live
  | step live site fetch _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact .step (.localStep allowed.1) live site fetch (ih allowed.2)

private theorem operation_permissions {op : Arm64.Instr} (admitted : Operation op) (s : Arm64.State)
    (p : Word) : (execute op s).mem.perm p = s.mem.perm p := by
  cases admitted with
  | localStep localOp => exact local_permissions _ localOp s p
  | call => rfl
  | pure effects => rw [effects.keepsMemory]

theorem LinkedExecution.keeps_permissions {imageAt : Image → Arm64.Program} {s out : Arm64.State}
    {events : List InstructionObservation} (run : LinkedExecution imageAt s events out) (p : Word) :
    out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | step form _ _ _ _ ih => exact ih.trans (operation_permissions form _ p)

private theorem operation_accesses {op : Arm64.Instr} (admitted : Operation op) (s : Arm64.State)
    (live : (execute op s).status = .Running) : ∀ a ∈ dataAccesses op s, a.Allowed s.mem := by
  cases admitted with
  | localStep localOp => exact local_accesses _ s localOp live
  | call => simp [dataAccesses]
  | pure effects => simp [effects.noAccess]

private theorem call_projection (s : Arm64.State) (d : Word) :
    CPUProjection (execute (.bl d) s) = execute (.bl d) (CPUProjection s) := by
  cases s
  rfl

private theorem operation_interleaves {op : Arm64.Instr} (admitted : Operation op) (protectedRegion : Word → Prop)
    (s t : Arm64.State) (cpu : CPUProjection s = CPUProjection t) (memory : SameCellsOn protectedRegion s.mem t.mem)
    (accesses : ProtectedAccesses protectedRegion op s) (live : (execute op s).status = .Running) :
    CPUProjection (execute op s) = CPUProjection (execute op t) ∧
      SameCellsOn protectedRegion (execute op s).mem (execute op t).mem ∧
      GlobalTail (execute op t) = GlobalTail t := by
  cases admitted with
  | localStep allowed => exact local_interleaving protectedRegion _ allowed s t cpu memory accesses live
  | call d =>
    refine ⟨?_, memory, rfl⟩
    rw [call_projection, call_projection, cpu]
  | pure effects =>
    refine ⟨?_, ?_, effects.keepsPlatform t⟩
    · rw [effects.projects, effects.projects, cpu]
    · rwa [effects.keepsMemory, effects.keepsMemory]

private theorem observation_permission {program : Arm64.Program} {scope : BorrowScope} {s : Arm64.State}
    {op : Arm64.Instr} (g : ScopedPermissions scope s.mem) (allowed : Operation op)
    (fetched : program.fetchMem s.mem s.pc = some op)
    (running : (execute op s).status = .Running) :
    CallAccess scope (observedAccessEvent (instructionObservation op s)) := by
  have executable := fetchMem_some_canExec program s.mem s.pc op fetched
  have touch := operation_accesses allowed s running
  refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
  · rintro addr (⟨k, hk, rfl⟩ | ⟨a, present, read, k, hk, rfl⟩)
    · exact g.execute _ ((allPerm_true_iff s.mem (·.x) s.pc 4).mp executable k hk)
    · have granted := touch a present
      simp only [DataAccess.Allowed, read, Bool.false_eq_true, if_false, Arm64.Memory.canRead,
        Bool.and_eq_true] at granted
      exact g.read _ ((allPerm_true_iff s.mem (·.r) a.address a.bytes).mp granted.1 k hk)
  · rintro addr ⟨a, present, write, k, hk, rfl⟩
    have granted := touch a present
    simp only [DataAccess.Allowed, write, if_true] at granted
    exact g.write _ ((allPerm_true_iff s.mem (fun p => p.w && !p.x) a.address a.bytes).mp granted k hk)

theorem LinkedExecution.borrowed_accesses {imageAt : Image → Arm64.Program} {scope : BorrowScope} {s out : Arm64.State}
    {obs : List InstructionObservation} (run : LinkedExecution imageAt s obs out) (g : ScopedPermissions scope s.mem) :
    ∀ e ∈ obs, CallAccess scope (observedAccessEvent e) := by
  induction run with
  | nil => simp
  | step allowed _ _ fetched rest ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | hit
    · exact observation_permission g allowed fetched rest.first_running
    · exact ih (g.transport (operation_permissions allowed _)) _ hit

inductive LinkedSchedule (imageAt : Image → Arm64.Program) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (tick : Nat) (s : Arm64.State) : LinkedSchedule imageAt env tick s [] s
  | step {tick : Nat} {s out : Arm64.State} {op : Arm64.Instr} {routine : Image} {rest : List InstructionObservation}
      (allowed : Operation op)
      (running : (env.advance tick s).status = .Running)
      (site : (imageAt routine).fetch (env.advance tick s).pc = some op)
      (fetched : (imageAt routine).fetchMem (env.advance tick s).mem (env.advance tick s).pc = some op)
      (global : GlobalTail (execute op (env.advance tick s)) = GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (tail : LinkedSchedule imageAt env (tick + 1) (execute op (env.advance tick s)) rest out) :
      LinkedSchedule imageAt env tick s (instructionObservation op (env.advance tick s) :: rest) out

theorem LinkedExecution.scheduled_owned {imageAt : Image → Arm64.Program} {s out : Arm64.State} {obs : List InstructionObservation}
    (run : LinkedExecution imageAt s obs out) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (owned : ∀ e ∈ obs, CallAccess scope (observedAccessEvent e)) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, LinkedSchedule imageAt env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing tick actual with
  | nil _ _ => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out op routine obs allowed running site fetched rest ih =>
    let advanced := env.advance tick actual
    have access := owned _ List.mem_cons_self
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc advancedCPU).symm
    have nextFetch : (imageAt routine).fetchMem advanced.mem advanced.pc = some op := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses scope.protected op s := by
      intro a present j hj
      cases write : a.write
      · exact access.1 _ (.inr ⟨a, present, write, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, write, j, hj, rfl⟩)
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      operation_interleaves allowed scope.protected s advanced advancedCPU advancedCells protect rest.first_running
    have nextRunning : advanced.status = .Running := (congrArg Arm64.State.status advancedCPU).symm.trans running
    have observations := observation_of_cpu_projections op s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe
    obtain ⟨result, later, regs, memory⟩ := ih (fun e hit => owned e (List.mem_cons_of_mem _ hit)) (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step allowed nextRunning (by rwa [pc]) nextFetch globals safe later, regs, memory⟩

theorem LinkedExecution.scheduled {imageAt : Image → Arm64.Program} {s out : Arm64.State} {obs : List InstructionObservation}
    (run : LinkedExecution imageAt s obs out) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (g : ScopedPermissions scope s.mem) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, LinkedSchedule imageAt env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem :=
  run.scheduled_owned env (run.borrowed_accesses g) tick actual cpu cells

end Crypto.ARM64.Linked
