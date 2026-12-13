import Proofs.AES128CTR.ARM64Linked

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)
open Crypto.Poly1305.ARM64 (LinkedOperation local_accesses local_interleaving local_permissions)

private theorem operation_permissions {op : Arm64.Instr} (admitted : LinkedOperation op) (s : Arm64.State)
    (p : BitVec 64) : (execute op s).mem.perm p = s.mem.perm p := by
  cases admitted with
  | localStep localOp => exact local_permissions _ localOp s p
  | call => rfl

private theorem operation_accesses {op : Arm64.Instr} (admitted : LinkedOperation op) (s : Arm64.State)
    (live : (execute op s).status = .Running) : ∀ a ∈ dataAccesses op s, a.Allowed s.mem := by
  cases admitted with
  | localStep localOp => exact local_accesses _ s localOp live
  | call => simp [dataAccesses]

private theorem call_projection (s : Arm64.State) (d : BitVec 64) :
    CPUProjection (execute (.bl d) s) = execute (.bl d) (CPUProjection s) := by
  cases s
  rfl

private theorem operation_interleaves {op : Arm64.Instr} (admitted : LinkedOperation op) (protectedRegion : BitVec 64 → Prop)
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

private theorem observation_permission {program : Arm64.Program} {scope : BorrowScope} {s : Arm64.State}
    {op : Arm64.Instr} (g : ScopedPermissions scope s.mem) (allowed : LinkedOperation op)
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

theorem CtrNativeRun.first_running {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (run : CtrNativeRun base s events out) : s.status = .Running := by
  cases run with
  | nil _ live => exact live
  | step _ live _ _ _ => exact live

theorem CtrNativeRun.borrowed_accesses {base : BitVec 64} {scope : BorrowScope} {s out : Arm64.State}
    {obs : List InstructionObservation} (run : CtrNativeRun base s obs out) (g : ScopedPermissions scope s.mem) :
    ∀ e ∈ obs, CallAccess scope (observedAccessEvent e) := by
  induction run with
  | nil => simp
  | step allowed _ _ fetched rest ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | hit
    · exact observation_permission g allowed fetched rest.first_running
    · exact ih (g.transport (operation_permissions allowed _)) _ hit

inductive CtrSchedule (base : BitVec 64) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (tick : Nat) (s : Arm64.State) : CtrSchedule base env tick s [] s
  | step {tick : Nat} {s out : Arm64.State} {op : Arm64.Instr} {routine : CtrRoutine} {rest : List InstructionObservation}
      (allowed : LinkedOperation op)
      (running : (env.advance tick s).status = .Running)
      (site : (routine.program base).fetch (env.advance tick s).pc = some op)
      (fetched : (routine.program base).fetchMem (env.advance tick s).mem (env.advance tick s).pc = some op)
      (global : GlobalTail (execute op (env.advance tick s)) = GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (tail : CtrSchedule base env (tick + 1) (execute op (env.advance tick s)) rest out) :
      CtrSchedule base env tick s (instructionObservation op (env.advance tick s) :: rest) out

theorem CtrNativeRun.scheduled {base : BitVec 64} {s out : Arm64.State} {obs : List InstructionObservation}
    (run : CtrNativeRun base s obs out) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (g : ScopedPermissions scope s.mem) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, CtrSchedule base env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing tick actual with
  | nil _ _ => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out op routine obs allowed running site fetched rest ih =>
    let advanced := env.advance tick actual
    have access := observation_permission g allowed fetched rest.first_running
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc advancedCPU).symm
    have nextFetch : (routine.program base).fetchMem advanced.mem advanced.pc = some op := by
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
    obtain ⟨result, later, regs, memory⟩ := ih (g.transport (operation_permissions allowed s)) (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step allowed nextRunning (by rwa [pc]) nextFetch globals safe later, regs, memory⟩

theorem CtrNativeRun.scheduled_owned {base : BitVec 64} {s out : Arm64.State} {obs : List InstructionObservation}
    (run : CtrNativeRun base s obs out) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (owned : ∀ e ∈ obs, CallAccess scope (observedAccessEvent e)) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, CtrSchedule base env tick actual obs actualOut ∧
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
    have nextFetch : (routine.program base).fetchMem advanced.mem advanced.pc = some op := by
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
    obtain ⟨result, later, regs, memory⟩ := ih (fun e he => owned e (List.mem_cons_of_mem _ he)) (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step allowed nextRunning (by rwa [pc]) nextFetch globals safe later, regs, memory⟩

end Crypto.AES128CTR.ARM64
