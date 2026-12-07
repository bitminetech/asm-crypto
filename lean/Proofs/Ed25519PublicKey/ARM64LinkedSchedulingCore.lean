import Proofs.Ed25519PublicKey.ARM64LinkedCore
import Proofs.X25519Invert.ARM64Linked
import Proofs.Ed25519PublicKey.LinkedScope

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)
open Crypto.X25519.Invert.ARM64 (StepForm variableShift skipProduct)

private theorem linkedForms {i : Arm64.Instr} (allowed : linkedInstruction i = true) :
    StepForm i ∨ i = scalarShift := by
  simp only [linkedInstruction, Bool.or_eq_true] at allowed
  rcases allowed with localForm | special
  · exact .inl (.localStep localForm)
  · cases i with
    | bl d => exact .inl (.call d)
    | _ =>
      simp only [linkedControl, decide_eq_true_eq] at special
      rcases special with mask | pow | skip
      · exact .inr mask
      · exact .inl (pow.symm ▸ StepForm.shift)
      · exact .inl (skip.symm ▸ StepForm.skip)

private theorem maskShift_projection (s : Arm64.State) :
    CPUProjection (execute scalarShift s) = execute scalarShift (CPUProjection s) := by
  cases s
  rfl

private theorem maskShift_global (s : Arm64.State) : GlobalTail (execute scalarShift s) = GlobalTail s := by
  cases s
  rfl

theorem linked_keeps_permissions {i : Arm64.Instr} (allowed : linkedInstruction i = true) (s : Arm64.State) :
    ∀ p, (execute i s).mem.perm p = s.mem.perm p := by
  rcases linkedForms allowed with form | rfl
  · exact form.keeps_permissions s
  · intro _
    rfl

theorem linked_accesses {i : Arm64.Instr} (allowed : linkedInstruction i = true) (s : Arm64.State)
    (live : (execute i s).status = .Running) :
    ∀ a ∈ dataAccesses i s, a.Allowed s.mem := by
  rcases linkedForms allowed with form | rfl
  · exact form.permits_data s live
  · simp [dataAccesses, scalarShift]

theorem linked_interleaves {i : Arm64.Instr} (allowed : linkedInstruction i = true) (protectedRegion : BitVec 64 → Prop)
    (serial actual : Arm64.State) (cpu : CPUProjection serial = CPUProjection actual)
    (cells : SameCellsOn protectedRegion serial.mem actual.mem)
    (accesses : ProtectedAccesses protectedRegion i serial) (live : (execute i serial).status = .Running) :
    CPUProjection (execute i serial) = CPUProjection (execute i actual) ∧
      SameCellsOn protectedRegion (execute i serial).mem (execute i actual).mem ∧
      GlobalTail (execute i actual) = GlobalTail actual := by
  rcases linkedForms allowed with form | rfl
  · exact form.interleaves protectedRegion serial actual cpu cells accesses live
  · refine ⟨?_, cells, maskShift_global actual⟩
    rw [maskShift_projection, maskShift_projection, cpu]

private theorem observed_permission {program : Arm64.Program} {scope : BorrowScope} {s : Arm64.State}
    {i : Arm64.Instr} (permissions : ScopedPermissions scope s.mem) (form : linkedInstruction i = true)
    (fetched : program.fetchMem s.mem s.pc = some i) (live : (execute i s).status = .Running) :
    CallAccess scope (observedAccessEvent (instructionObservation i s)) := by
  have executable := fetchMem_some_canExec program s.mem s.pc i fetched
  have touch := linked_accesses form s live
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

theorem LinkedReplay.running {s t : Arm64.State} {events} (path : LinkedReplay s events t) :
    s.status = .Running := by cases path <;> assumption

theorem LinkedReplay.borrowed_accesses {s t : Arm64.State} {events} (path : LinkedReplay s events t)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    ∀ event ∈ events, CallAccess scope (observedAccessEvent event) := by
  induction path with
  | nil => simp
  | step form _ _ fetched rest ih =>
    intro event hit
    rcases List.mem_cons.mp hit with rfl | reached
    · exact observed_permission permissions form fetched rest.running
    · exact ih (permissions.transport (linked_keeps_permissions form _)) _ reached

inductive LinkedSchedule {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (tick : Nat) (s : Arm64.State) : LinkedSchedule env tick s [] s
  | step {tick : Nat} {s out : Arm64.State} {i : Arm64.Instr} {image : Arm64.Program}
      {rest : List InstructionObservation}
      (form : linkedInstruction i = true) (live : (env.advance tick s).status = .Running)
      (decoded : image.fetch (env.advance tick s).pc = some i)
      (fetched : image.fetchMem (env.advance tick s).mem (env.advance tick s).pc = some i)
      (global : GlobalTail (execute i (env.advance tick s)) = GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation i (env.advance tick s))) (env.event tick s))
      (tail : LinkedSchedule env (tick + 1) (execute i (env.advance tick s)) rest out) :
      LinkedSchedule env tick s (instructionObservation i (env.advance tick s) :: rest) out

theorem LinkedReplay.scheduled {s out : Arm64.State} {events : List InstructionObservation}
    (path : LinkedReplay s events out) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (permissions : ScopedPermissions scope s.mem) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, LinkedSchedule env tick actual events actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction path generalizing tick actual with
  | nil => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out i events image form live decoded fetched rest ih =>
    let advanced := env.advance tick actual
    have access := observed_permission permissions form fetched rest.running
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p held =>
      (cells p held).trans (env.cells tick actual trivial p held)
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc advancedCPU).symm
    have nextFetch : image.fetchMem advanced.mem advanced.pc = some i := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses scope.protected i s := by
      intro a present j hj
      cases write : a.write
      · exact access.1 _ (.inr ⟨a, present, write, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, write, j, hj, rfl⟩)
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      linked_interleaves form scope.protected s advanced advancedCPU advancedCells protect rest.running
    have nextRunning : advanced.status = .Running := (congrArg Arm64.State.status advancedCPU).symm.trans live
    have observations := observation_of_cpu_projections i s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe
    obtain ⟨result, later, regs, memory⟩ := ih (permissions.transport (linked_keeps_permissions form s))
      (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step form nextRunning (by rwa [pc]) nextFetch globals safe later, regs, memory⟩

end Crypto.Ed25519.PublicKey.ARM64
