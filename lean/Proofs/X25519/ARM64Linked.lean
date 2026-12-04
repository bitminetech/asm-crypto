import Proofs.X25519.ARM64FinishFunctional
import Proofs.X25519.ARM64MaskReplay

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay localInstruction)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)

inductive ImageAt (base : BitVec 64) : Arm64.Program → Prop where
  | ladder : ImageAt base (image base)
  | field (job : Work) :
      ImageAt base (WorkImage job (base + BitVec.ofNat 64 (routineOffset (.work job : CallPlan).routine)))
  | swap :
      ImageAt base (Crypto.X25519Cswap.ARM64.image (base + BitVec.ofNat 64 (routineOffset .cswap)))
  | inverse (routine : Invert.ARM64.Routine) : ImageAt base (routine.image (invertBase base))

inductive StepForm : Arm64.Instr → Prop where
  | ordinary {op : Arm64.Instr} (form : Invert.ARM64.StepForm op) : StepForm op
  | indexed : StepForm indexedShift

theorem StepForm.permits_data {op : Arm64.Instr} (form : StepForm op) (s : Arm64.State)
    (running : (execute op s).status = .Running) :
    ∀ a ∈ dataAccesses op s, a.Allowed s.mem := by
  cases form with
  | ordinary old => exact old.permits_data s running
  | indexed => simp [indexedShift, dataAccesses]

theorem StepForm.keeps_permissions {op : Arm64.Instr} (form : StepForm op) (s : Arm64.State) :
    ∀ p, (execute op s).mem.perm p = s.mem.perm p := by
  cases form with
  | ordinary old => exact old.keeps_permissions s
  | indexed => intro p; rw [indexedShift_effect]; rfl

private theorem indexed_projection (s : Arm64.State) :
    CPUProjection (execute indexedShift s) = execute indexedShift (CPUProjection s) := by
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
  | ordinary old => exact old.interleaves protectedRegion serial actual cpu cells accesses live
  | indexed =>
    refine ⟨?_, ?_, ?_⟩
    · rw [indexed_projection, indexed_projection, cpu]
    · rw [indexedShift_effect, indexedShift_effect]
      exact cells
    · rw [indexedShift_effect]
      rfl

inductive LinkedReplay (base : BitVec 64) : Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (s : Arm64.State) (live : s.status = .Running) : LinkedReplay base s [] s
  | step {program : Arm64.Program} {op : Arm64.Instr} {s out : Arm64.State} {events : List InstructionObservation}
      (form : StepForm op) (live : s.status = .Running) (linked : ImageAt base program)
      (decoded : program.fetch s.pc = some op)
      (fetched : program.fetchMem s.mem s.pc = some op)
      (tail : LinkedReplay base (execute op s) events out) :
      LinkedReplay base s (instructionObservation op s :: events) out

theorem LinkedReplay.running {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (path : LinkedReplay base s events out) : s.status = .Running := by
  cases path <;> assumption

theorem LinkedReplay.append {base : BitVec 64} {s middle out : Arm64.State} {left right : List InstructionObservation}
    (front : LinkedReplay base s left middle) (back : LinkedReplay base middle right out) :
    LinkedReplay base s (left ++ right) out := by
  induction front with
  | nil => exact back
  | step form live linked decoded fetched _ ih => exact .step form live linked decoded fetched (ih back)

theorem LinkedReplay.ofReplay {base : BitVec 64} {program : Arm64.Program} {s out : Arm64.State}
    {code : List Arm64.Instr} {events : List InstructionObservation}
    (path : Replay program s code events out) (linked : ImageAt base program)
    (forms : ∀ op ∈ code, StepForm op) : LinkedReplay base s events out := by
  induction path with
  | nil s live => exact .nil s live
  | step live declared fetched path ih =>
    exact .step (forms _ List.mem_cons_self) live linked declared fetched
      (ih (fun op inTail => forms op (List.mem_cons_of_mem _ inTail)))

theorem LinkedReplay.ofLocal {base : BitVec 64} {program : Arm64.Program} {s out : Arm64.State}
    {code : List Arm64.Instr} {events : List InstructionObservation}
    (path : Replay program s code events out) (linked : ImageAt base program)
    (forms : code.all localInstruction = true) : LinkedReplay base s events out := by
  exact ofReplay path linked (fun op hit => .ordinary (.localStep (List.all_eq_true.mp forms op hit)))

theorem LinkedReplay.ofInverse {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (path : Invert.ARM64.LinkedReplay (invertBase base) s events out) :
    LinkedReplay base s events out := by
  induction path with
  | nil s live => exact .nil s live
  | step form live decoded fetched _ ih =>
    exact .step (.ordinary form) live (.inverse _) decoded fetched ih

theorem observed_permission {program : Arm64.Program} {scope : BorrowScope} {s : Arm64.State}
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

theorem LinkedReplay.borrowed_accesses {base : BitVec 64} {s out : Arm64.State}
    {events : List InstructionObservation} (path : LinkedReplay base s events out)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    ∀ event ∈ events, CallAccess scope (observedAccessEvent event) := by
  induction path with
  | nil => simp
  | step form _ _ _ fetched rest ih =>
    intro event hit
    rcases List.mem_cons.mp hit with rfl | reached
    · exact observed_permission permissions form fetched rest.running
    · exact ih (permissions.transport (form.keeps_permissions _)) _ reached

inductive LinkedSchedule (base : BitVec 64) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (tick : Nat) (s : Arm64.State) : LinkedSchedule base env tick s [] s
  | step {tick : Nat} {s out : Arm64.State} {op : Arm64.Instr} {program : Arm64.Program}
      {rest : List InstructionObservation}
      (form : StepForm op) (linked : ImageAt base program) (live : (env.advance tick s).status = .Running)
      (decoded : program.fetch (env.advance tick s).pc = some op)
      (fetched : program.fetchMem (env.advance tick s).mem (env.advance tick s).pc = some op)
      (global : GlobalTail (execute op (env.advance tick s)) = GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (tail : LinkedSchedule base env (tick + 1) (execute op (env.advance tick s)) rest out) :
      LinkedSchedule base env tick s (instructionObservation op (env.advance tick s) :: rest) out

theorem LinkedReplay.scheduled {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (path : LinkedReplay base s events out) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (permissions : ScopedPermissions scope s.mem) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, LinkedSchedule base env tick actual events actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction path generalizing tick actual with
  | nil => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step program op s out events form live linked decoded fetched rest ih =>
    let advanced := env.advance tick actual
    have access := observed_permission permissions form fetched rest.running
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p held =>
      (cells p held).trans (env.cells tick actual trivial p held)
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc advancedCPU).symm
    have nextFetch : program.fetchMem advanced.mem advanced.pc = some op := by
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
    obtain ⟨result, later, regs, memory⟩ := ih (permissions.transport (form.keeps_permissions s))
      (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step form linked nextRunning (by rwa [pc]) nextFetch globals safe later, regs, memory⟩

end Crypto.X25519.Ladder.ARM64
