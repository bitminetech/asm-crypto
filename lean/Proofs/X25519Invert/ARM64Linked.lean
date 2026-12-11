import Proofs.X25519Invert.ARM64Fragments

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)
open Crypto.Poly1305.ARM64 (Replay call_state localInstruction local_accesses local_codeLoaded
  local_interleaving local_permissions)

inductive Routine
  | invert
  | multiply

def Routine.image (base : BitVec 64) : Routine → Arm64.Program
  | .invert => Crypto.X25519.Invert.ARM64.image base
  | .multiply => mulImage (base + BitVec.ofNat 64 multiplyOffset)

inductive StepForm : Arm64.Instr → Prop where
  | localStep {op} (allowed : localInstruction op = true) : StepForm op
  | call (displacement : BitVec 64) : StepForm (.bl displacement)
  | shift : StepForm variableShift
  | skip : StepForm skipProduct

theorem StepForm.permits_data {op : Arm64.Instr} (form : StepForm op) (s : Arm64.State)
    (running : (execute op s).status = .Running) :
    ∀ a ∈ dataAccesses op s, a.Allowed s.mem := by
  cases form with
  | localStep allowed => exact local_accesses _ s allowed running
  | call d => simp [dataAccesses]
  | shift => simp [dataAccesses, variableShift]
  | skip => simp [dataAccesses, skipProduct]

theorem StepForm.keeps_permissions {op : Arm64.Instr} (form : StepForm op) (s : Arm64.State) :
    ∀ p, (execute op s).mem.perm p = s.mem.perm p := by
  cases form with
  | localStep allowed => exact local_permissions _ allowed s
  | call d => intro p; rw [call_state]; rfl
  | shift => rw [variableShift_memory]; intro p; rfl
  | skip => rw [skipProduct_memory]; intro p; rfl

private theorem StepForm.keeps_code {op : Arm64.Instr} (form : StepForm op)
    {program : Arm64.Program} (s : Arm64.State) (loaded : program.CodeLoaded s.mem) :
    program.CodeLoaded (execute op s).mem := by
  cases form with
  | localStep allowed => exact local_codeLoaded _ allowed _ loaded
  | call d => rw [call_state]; exact loaded
  | shift => rwa [variableShift_memory]
  | skip => rwa [skipProduct_memory]


private theorem call_projection (s : Arm64.State) (d : BitVec 64) :
    CPUProjection (execute (.bl d) s) = execute (.bl d) (CPUProjection s) := by
  cases s
  rfl

theorem StepForm.interleaves {op : Arm64.Instr} (form : StepForm op) (protectedRegion : BitVec 64 → Prop)
    (serial actual : Arm64.State)
    (cpu : CPUProjection serial = CPUProjection actual)
    (cells : SameCellsOn protectedRegion serial.mem actual.mem)
    (accesses : ProtectedAccesses protectedRegion op serial) (live : (execute op serial).status = .Running) :
    CPUProjection (execute op serial) = CPUProjection (execute op actual) ∧
      SameCellsOn protectedRegion (execute op serial).mem (execute op actual).mem ∧
      GlobalTail (execute op actual) = GlobalTail actual := by
  cases form with
  | localStep allowed => exact local_interleaving protectedRegion _ allowed serial actual cpu cells accesses live
  | call d =>
    refine ⟨?_, cells, rfl⟩
    rw [call_projection, call_projection, cpu]
  | shift =>
    refine ⟨?_, ?_, variableShift_global actual⟩
    · rw [variableShift_projection, variableShift_projection, cpu]
    · rw [variableShift_memory, variableShift_memory]
      exact cells
  | skip =>
    refine ⟨?_, ?_, skipProduct_global actual⟩
    · rw [skipProduct_projection, skipProduct_projection, cpu]
    · rw [skipProduct_memory, skipProduct_memory]
      exact cells

private theorem observed_permission {program : Arm64.Program} {scope : BorrowScope} {s : Arm64.State}
    {op : Arm64.Instr} (permissions : ScopedPermissions scope s.mem) (form : StepForm op)
    (fetched : program.fetchMem s.mem s.pc = some op) (live : (execute op s).status = .Running) :
    CallAccess scope (observedAccessEvent (instructionObservation op s)) := by
  have executable := fetchMem_some_canExec program s.mem s.pc op fetched
  have touch := form.permits_data s live
  refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
  · rintro addr (⟨k, hk, rfl⟩ | ⟨a, present, read, k, hk, rfl⟩)
    · exact permissions.execute _ ((allPerm_true_iff s.mem (·.x) s.pc 4).mp executable k hk)
    · have granted := touch a present
      simp only [DataAccess.Allowed, read, Bool.false_eq_true, if_false, Arm64.Memory.canRead,
        Bool.and_eq_true] at granted
      exact permissions.read _ ((allPerm_true_iff s.mem (·.r) a.address a.bytes).mp granted.1 k hk)
  · rintro addr ⟨a, present, write, k, hk, rfl⟩
    have granted := touch a present
    simp only [DataAccess.Allowed, write, if_true, Arm64.Memory.canWrite] at granted
    exact permissions.write _ ((allPerm_true_iff s.mem (fun p => p.w && !p.x) a.address a.bytes).mp granted k hk)

inductive LinkedReplay (base : BitVec 64) : Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (s : Arm64.State) (live : s.status = .Running) : LinkedReplay base s [] s
  | step {routine : Routine} {op : Arm64.Instr} {s out : Arm64.State} {events : List InstructionObservation}
      (form : StepForm op) (live : s.status = .Running)
      (decoded : (routine.image base).fetch s.pc = some op)
      (fetched : (routine.image base).fetchMem s.mem s.pc = some op)
      (tail : LinkedReplay base (execute op s) events out) :
      LinkedReplay base s (instructionObservation op s :: events) out

theorem LinkedReplay.running {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (path : LinkedReplay base s events out) : s.status = .Running := by cases path <;> assumption

theorem LinkedReplay.append {base : BitVec 64} {s middle out : Arm64.State} {left right : List InstructionObservation}
    (front : LinkedReplay base s left middle) (back : LinkedReplay base middle right out) :
    LinkedReplay base s (left ++ right) out := by
  induction front with
  | nil => exact back
  | step form live decoded fetched _ ih => exact .step form live decoded fetched (ih back)

theorem LinkedReplay.ofLocal {base : BitVec 64} {routine : Routine} {s out : Arm64.State} {ops : List Arm64.Instr}
    {events : List InstructionObservation} (path : Replay (routine.image base) s ops events out)
    (forms : ops.all localInstruction = true) : LinkedReplay base s events out := by
  induction path with
  | nil s live => exact .nil s live
  | step live decoded fetched path ih =>
    simp only [List.all_cons, Bool.and_eq_true] at forms
    exact .step (.localStep forms.1) live decoded fetched (ih forms.2)

theorem LinkedReplay.keeps_code {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (path : LinkedReplay base s events out) {program : Arm64.Program} (loaded : program.CodeLoaded s.mem) :
    program.CodeLoaded out.mem := by
  induction path with
  | nil => exact loaded
  | step form _ _ _ _ ih => exact ih (form.keeps_code _ loaded)

theorem LinkedReplay.keeps_permissions {base : BitVec 64} {s out : Arm64.State}
    {events : List InstructionObservation} (path : LinkedReplay base s events out) (p : BitVec 64) :
    out.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | step form _ _ _ _ ih => exact ih.trans (form.keeps_permissions _ p)

theorem LinkedReplay.canWrite_eq {base : BitVec 64} {s out : Arm64.State}
    {events : List InstructionObservation} (path : LinkedReplay base s events out)
    (p : BitVec 64) (n : Nat) : out.mem.canWrite p n = s.mem.canWrite p n := by
  rw [Bool.eq_iff_iff]
  simp only [Arm64.Memory.canWrite, allPerm_true_iff, path.keeps_permissions]

theorem LinkedReplay.borrowed_accesses {base : BitVec 64} {s out : Arm64.State}
    {events : List InstructionObservation} (path : LinkedReplay base s events out)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    ∀ event ∈ events, CallAccess scope (observedAccessEvent event) := by
  induction path with
  | nil => simp
  | step form _ _ fetched rest ih =>
    intro event hit
    rcases List.mem_cons.mp hit with rfl | reached
    · exact observed_permission permissions form fetched rest.running
    · exact ih (permissions.transport (form.keeps_permissions _)) _ reached

theorem CallSite.linkedCall (site : CallSite) {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedReplay base s [instructionObservation site.instruction s] (site.enter s) := by
  have called := site.replay pc loaded live
  cases called with
  | step live decoded fetched tail =>
    exact .step (routine := .invert) (.call site.displacement) live decoded fetched (.nil _ tail.running)


inductive LinkedSchedule (base : BitVec 64) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (tick : Nat) (s : Arm64.State) : LinkedSchedule base env tick s [] s
  | step {tick : Nat} {s out : Arm64.State} {op : Arm64.Instr} {routine : Routine}
      {rest : List InstructionObservation}
      (form : StepForm op) (live : (env.advance tick s).status = .Running)
      (decoded : (routine.image base).fetch (env.advance tick s).pc = some op)
      (fetched : (routine.image base).fetchMem (env.advance tick s).mem (env.advance tick s).pc = some op)
      (global : GlobalTail (execute op (env.advance tick s)) = GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (tail : LinkedSchedule base env (tick + 1) (execute op (env.advance tick s)) rest out) :
      LinkedSchedule base env tick s (instructionObservation op (env.advance tick s) :: rest) out

theorem LinkedReplay.scheduled_owned {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (path : LinkedReplay base s events out) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (owned : ∀ event ∈ events, CallAccess scope (observedAccessEvent event))
    (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, LinkedSchedule base env tick actual events actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction path generalizing tick actual with
  | nil => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step routine op s out events form live decoded fetched rest ih =>
    let advanced := env.advance tick actual
    have access := owned (instructionObservation op s) (List.mem_cons_self)
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p held =>
      (cells p held).trans (env.cells tick actual trivial p held)
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc advancedCPU).symm
    have nextFetch : (routine.image base).fetchMem advanced.mem advanced.pc = some op := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses scope.protected op s := by
      intro a present j hj
      cases write : a.write
      · exact access.1 _ (.inr ⟨a, present, write, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, write, j, hj, rfl⟩)
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      form.interleaves scope.protected s advanced advancedCPU advancedCells protect rest.running
    have nextRunning : advanced.status = .Running := (congrArg Arm64.State.status advancedCPU).symm.trans live
    have observations := observation_of_cpu_projections op s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe
    obtain ⟨result, later, regs, memory⟩ := ih (fun event hit => owned event (List.mem_cons_of_mem _ hit))
      (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step form nextRunning (by rwa [pc]) nextFetch globals safe later, regs, memory⟩

end Crypto.X25519.Invert.ARM64
