import Proofs.SHA512Final.ARM64Equal
import Proofs.BlsFpSqrt.ARMStandardViewReplay

namespace Crypto.SHA512Update.ARM64

open Crypto.Baseline
open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PublicKey.ARM64
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)
open Crypto.SHA512Final.ARM64 (FramedSchedule framed_schedule)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem restrictPerm)
open Crypto.BlsFpSqrt.ARM64.Standard
  (actual_fetch linked_view linked_write_frame view_pc view_live)

private theorem admitted_operation {i : Arm64.Instr} (form : linkedInstruction i = true) :
    Crypto.ARM64.Linked.Operation i := by
  simp only [linkedInstruction, Bool.or_eq_true] at form
  rcases form with localForm | branch
  · exact .localStep localForm
  · cases i with
    | bl d => exact .call d
    | _ =>
      simp only [linkedControl, decide_eq_true_eq] at branch
      rcases branch with mask | shift | skip
      · exact mask.symm ▸ .pure (Crypto.ARM64.Linked.PureOperation.variableShiftRight64 .x9 .x9 .x10)
      · exact shift.symm ▸ .pure (Crypto.ARM64.Linked.PureOperation.variableShiftRight64 .x9 .x9 .x20)
      · exact skip.symm ▸ .pure (Crypto.ARM64.Linked.PureOperation.testBit .W32 false .x9 0 24#64)

private theorem restrict_exclusive_cell (scope : BorrowScope) (m : Arm64.Memory) (p : Word)
    (owned : scope.exclusive p) : (restrictMem scope m).cells p = m.cells p := by
  unfold restrictMem restrictPerm
  have held : scope.protected p := .inr owned
  rcases h : m.cells p with _ | ⟨_ | perm, byte⟩
  · simp [h]
  · simp [h, held]
  · cases perm <;> simp [h, held, owned]

/-- Prove access ownership on the bounded view and retire each step on the caller's
physical memory, preserving write authority on shared and unrelated regions. -/
private theorem scheduled_actual {scope : BorrowScope} {s out : Arm64.State} {events}
    (path : LinkedReplay s events out) (permissions : ScopedPermissions scope s.mem)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (actual : Arm64.State)
    (projected : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem (restrictMem scope actual.mem)) :
    ∃ final, LinkedSchedule env tick actual events final ∧ CPUProjection out = CPUProjection final ∧
      SameCellsOn scope.protected out.mem (restrictMem scope final.mem) ∧
      ∀ p, scope.shared p → ¬scope.exclusive p → final.mem.cells p = actual.mem.cells p := by
  induction path generalizing tick actual with
  | nil => exact ⟨actual, .nil _ _, projected, cells, fun _ _ _ => rfl⟩
  | @step s out i events image form live decoded fetched rest ih =>
    let advanced := env.advance tick actual
    let masked := Crypto.BlsFpSqrt.ARM64.Standard.view scope advanced
    have originalPC : CPUProjection s = CPUProjection advanced := projected.trans (env.cpu tick actual).symm
    have viewCPU (t : Arm64.State) :
        CPUProjection (Crypto.BlsFpSqrt.ARM64.Standard.view scope t) = CPUProjection t := by cases t; rfl
    have scopedCPU : CPUProjection s = CPUProjection masked := originalPC.trans (viewCPU _).symm
    have scopedCells : SameCellsOn scope.protected s.mem masked.mem := by
      intro p held
      change s.mem.cells p = (restrictMem scope advanced.mem).cells p
      apply (cells p held).trans
      change _ = (restrictMem scope (env.advance tick actual).mem).cells p
      simp only [restrictMem, ← env.cells tick actual trivial p held]
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc originalPC).symm
    have liveActual : advanced.status = .Running := (congrArg Arm64.State.status originalPC).symm.trans live
    have replay : LinkedReplay s (instructionObservation i s :: events) out :=
      .step form live decoded fetched rest
    have observed := replay.borrowed_accesses permissions (instructionObservation i s) (List.mem_cons_self ..)
    have scopedFetch : image.fetchMem masked.mem masked.pc = some i := by
      apply fetch_same_cells (s := s) (t := masked) (congrArg Arm64.State.pc scopedCPU).symm fetched
      intro j
      exact (scopedCells _ (observed.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have physicalFetch := actual_fetch (sc := scope) (s := advanced) scopedFetch
    have protects : ProtectedAccesses scope.protected i s := by
      intro a present j hj
      cases writes : a.write
      · exact observed.1 _ (.inr ⟨a, present, writes, j, hj, rfl⟩)
      · exact .inr (observed.2.1 _ ⟨a, present, writes, j, hj, rfl⟩)
    obtain ⟨nextCPU, nextCells, _⟩ :=
      linked_interleaves form scope.protected s masked scopedCPU scopedCells protects rest.running
    have scopedRunning : (execute i masked).status = .Running :=
      (congrArg Arm64.State.status nextCPU).symm.trans rest.running
    have executes := linked_view (admitted_operation form) scope advanced scopedRunning
    have sameCPU := nextCPU.trans ((congrArg CPUProjection executes).trans (viewCPU _))
    have sameCells : SameCellsOn scope.protected (execute i s).mem
        (restrictMem scope (execute i advanced).mem) := by
      intro p held
      exact (nextCells p held).trans (congrArg (fun t : Arm64.State => t.mem.cells p) executes)
    obtain ⟨final, tail, finalCPU, finalCells, frame⟩ :=
      ih (permissions.transport (linked_keeps_permissions form s)) (tick + 1) _ sameCPU sameCells
    have event := observation_of_cpu_projections i s advanced originalPC sameCPU
    have safe := borrow_accesses_race_free _ _ _ observed (env.accesses tick actual trivial)
    have globals := (linked_interleaves form (fun _ => True) advanced advanced rfl
      (fun _ _ => rfl) (fun _ _ _ _ => trivial)
      ((congrArg Arm64.State.status sameCPU).symm.trans rest.running)).2.2
    rw [event] at safe ⊢
    refine ⟨final, .step form liveActual (by rwa [pc]) physicalFetch globals safe tail, finalCPU, finalCells, ?_⟩
    intro p shared outside
    exact (frame p shared outside).trans
      ((linked_write_frame (admitted_operation form) scope advanced scopedRunning p outside).trans
        (env.cells tick actual trivial p (.inl shared)).symm)

private theorem ordinary_abi_of_projection {s out actual final : Arm64.State}
    (projected : CPUProjection s = CPUProjection actual)
    (regs : CPUProjection out = CPUProjection final)
    (abi : OrdinaryABI s out) : OrdinaryABI actual final := by
  have initialReg (r : Arm64.Reg) : s.readReg64 r = actual.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun c => c.readReg64 r) projected
  have finalReg (r : Arm64.Reg) : out.readReg64 r = final.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun c => c.readReg64 r) regs
  have initialStack : s.sp = actual.sp := by
    change (CPUProjection s).sp = (CPUProjection actual).sp
    exact congrArg Arm64.State.sp projected
  have finalStack : out.sp = final.sp := by
    change (CPUProjection out).sp = (CPUProjection final).sp
    exact congrArg Arm64.State.sp regs
  have finalPC : out.pc = final.pc := by
    change (CPUProjection out).pc = (CPUProjection final).pc
    exact congrArg Arm64.State.pc regs
  have finalStatus : out.status = final.status := by
    change (CPUProjection out).status = (CPUProjection final).status
    exact congrArg Arm64.State.status regs
  have scheduledABI : OrdinaryABI actual final :=
    ⟨finalStack.symm.trans (abi.stack.trans initialStack),
      finalPC.symm.trans (abi.returnPC.trans (initialReg .lr)),
      fun i => (finalReg _).symm.trans ((abi.saved i).trans (initialReg _)),
      (finalReg _).symm.trans abi.status, finalStatus.symm.trans abi.live⟩
  exact scheduledABI

theorem native_restricted_schedule {scope : BorrowScope} {s out : Arm64.State} {events}
    (path : LinkedReplay s events out) (permissions : ScopedPermissions scope s.mem)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (actual : Arm64.State)
    (projected : CPUProjection s = CPUProjection actual)
    (sharedCells : SameCellsOn scope.protected s.mem (restrictMem scope actual.mem))
    (abi : OrdinaryABI s out) :
    ∃ final, (∀ fpcr, FramedSchedule env tick ⟨actual, fpcr⟩ events ⟨final, fpcr⟩) ∧
      CPUProjection out = CPUProjection final ∧ SameCellsOn scope.exclusive out.mem final.mem ∧
      OrdinaryABI actual final ∧
      (∀ p, scope.shared p → ¬ scope.exclusive p → final.mem.cells p = actual.mem.cells p) := by
  obtain ⟨final, steps, regs, cells, frame⟩ := scheduled_actual path permissions env tick actual projected sharedCells
  have scheduledABI := ordinary_abi_of_projection projected regs abi
  exact ⟨final, framed_schedule steps, regs, fun p h =>
    (cells p (.inr h)).trans (restrict_exclusive_cell scope final.mem p h), scheduledABI, frame⟩

theorem native_schedule {scope : BorrowScope} {s out : Arm64.State} {events}
    (path : LinkedReplay s events out) (permissions : ScopedPermissions scope s.mem)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (actual : Arm64.State)
    (projected : CPUProjection s = CPUProjection actual)
    (sharedCells : SameCellsOn scope.protected s.mem actual.mem)
    (abi : OrdinaryABI s out) :
    ∃ final, (∀ fpcr, FramedSchedule env tick ⟨actual, fpcr⟩ events ⟨final, fpcr⟩) ∧
      CPUProjection out = CPUProjection final ∧ SameCellsOn scope.protected out.mem final.mem ∧
      OrdinaryABI actual final ∧
      (∀ p, scope.shared p → ¬ scope.exclusive p → final.mem.cells p = actual.mem.cells p) := by
  obtain ⟨final, steps, regs, cells⟩ := path.scheduled env permissions tick actual projected sharedCells
  have scheduledABI := ordinary_abi_of_projection projected regs abi
  refine ⟨final, framed_schedule steps, regs, cells, scheduledABI, ?_⟩
  intro p shared outside
  exact (cells p (.inl shared)).symm.trans
    ((path.frame_outside_exclusive permissions p outside).trans (sharedCells p (.inl shared)))

end Crypto.SHA512Update.ARM64
