import Proofs.SHA512Final.ARM64Equal
import Proofs.SHA512OneShot.ARM64ObservedOps
import Proofs.Ed25519PublicKey.ARM64LinkedGrantsCore

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Baseline
open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PublicKey.ARM64
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)
open Crypto.SHA512Final.ARM64 (FramedSchedule framed_schedule)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)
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

set_option maxHeartbeats 5000000 in
private theorem local_keeps_vectors {i : Arm64.Instr}
    (form : Crypto.Poly1305.ARM64.localInstruction i = true)
    (s : Arm64.State) : (execute i s).vregs = s.vregs := by
  cases i <;> simp only [Crypto.Poly1305.ARM64.localInstruction, permittedInstruction,
    Crypto.Poly1305.ARM64.extraScalar, Bool.or_false, Bool.false_or, Bool.false_eq_true] at form
  all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalImm,
    Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift, Arm64.execAddSubShift,
    Arm64.execAddSubExt, Arm64.execAddSubCarry, Arm64.execDataProc1, Arm64.execDataProc3,
    Arm64.execCondSelect, Arm64.execLdr, Arm64.execStr, Arm64.execLdp, Arm64.execStp,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.writeReg32,
    Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.State.setPState, Arm64.State.setStatus]
  all_goals repeat' split
  all_goals rfl

private theorem execute_keeps_vectors {i : Arm64.Instr} (form : linkedInstruction i = true)
    (s : Arm64.State) : (execute i s).vregs = s.vregs := by
  simp only [linkedInstruction, Bool.or_eq_true] at form
  rcases form with localForm | branch
  · exact local_keeps_vectors localForm s
  · cases i with
    | bl d => rfl
    | _ =>
      simp only [linkedControl, decide_eq_true_eq] at branch
      rcases branch with mask | shift | skip
      · rw [mask]
        rfl
      · rw [shift]
        rfl
      · rw [skip]
        simp only [Crypto.X25519.Invert.ARM64.skipProduct, Crypto.ARM64.Linked.test_bit_step]
        split <;> rfl

private theorem schedule_keeps_vectors {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick s events out}
    (steps : LinkedSchedule env tick s events out) : out.vregs = s.vregs := by
  induction steps with
  | nil => rfl
  | @step tick s out i image rest form live decoded fetched global safe tail ih =>
      have envVectors := congrArg Arm64.State.vregs (env.cpu tick s)
      exact ih.trans ((execute_keeps_vectors form _).trans envVectors)

/-- Prove access ownership on the bounded view and retire each step on the caller's
physical memory, preserving write authority on shared and unrelated regions. -/
private theorem scheduled_actual {scope : BorrowScope} {s out : Arm64.State} {events}
    {policy : Address → Option Arm64.Perm}
    (stable : ∀ p, ∀ f ∈ policy p, f.lazyFree = false)
    (policyRights : ∀ mem, ScopedPermissions scope (memoryView policy mem))
    (path : LinkedReplay s events out) (permissions : ScopedPermissions scope s.mem)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (actual : Arm64.State)
    (projected : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem (memoryView policy actual.mem))
    (grants : PermissionView policy actual.mem) :
    ∃ final, LinkedSchedule env tick actual events final ∧ CPUProjection out = CPUProjection final ∧
      SameCellsOn scope.protected out.mem (memoryView policy final.mem) ∧
      ∀ p, scope.shared p → ¬scope.exclusive p → final.mem.cells p = actual.mem.cells p := by
  induction path generalizing tick actual with
  | nil => exact ⟨actual, .nil _ _, projected, cells, fun _ _ _ => rfl⟩
  | @step s out i events image form live decoded fetched rest ih =>
    let advanced := env.advance tick actual
    let masked := observedView policy advanced
    have originalPC : CPUProjection s = CPUProjection advanced := projected.trans (env.cpu tick actual).symm
    have viewCPU (t : Arm64.State) :
        CPUProjection (observedView policy t) = CPUProjection t := by cases t; rfl
    have scopedCPU : CPUProjection s = CPUProjection masked := originalPC.trans (viewCPU _).symm
    have scopedCells : SameCellsOn scope.protected s.mem masked.mem := by
      intro p held
      change s.mem.cells p = (memoryView policy advanced.mem).cells p
      apply (cells p held).trans
      change _ = (memoryView policy (env.advance tick actual).mem).cells p
      exact congrArg (fun b => some (policy p, b))
        (read8_of_cell p (env.cells tick actual trivial p held))
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc originalPC).symm
    have liveActual : advanced.status = .Running := (congrArg Arm64.State.status originalPC).symm.trans live
    have replay : LinkedReplay s (instructionObservation i s :: events) out :=
      .step form live decoded fetched rest
    have observed := replay.borrowed_accesses permissions (instructionObservation i s) (List.mem_cons_self ..)
    have scopedFetch : image.fetchMem masked.mem masked.pc = some i := by
      apply fetch_same_cells (s := s) (t := masked) (congrArg Arm64.State.pc scopedCPU).symm fetched
      intro j
      exact (scopedCells _ (observed.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have rights := policyRights actual.mem
    have advancedGrants := permissionView_env grants (env.cells tick actual trivial)
      (fun p h => by
        simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_true, Bool.and_eq_true] at h
        exact rights.read p h.1)
      (fun p h => .inr (rights.write p (by simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm] using h)))
      (fun p h => rights.execute p (by simpa [Arm64.Memory.canExec, Arm64.Memory.allPerm] using h))
    have executesHere := fetchMem_some_canExec image masked.mem masked.pc i scopedFetch
    have nativeExec := permissionView_exec advancedGrants executesHere
    have execEq : masked.mem.canExec advanced.pc 4 = advanced.mem.canExec advanced.pc 4 :=
      executesHere.trans nativeExec.symm
    have physicalFetch : image.fetchMem advanced.mem advanced.pc = some i := by
      have value : masked.mem.read32 advanced.pc = advanced.mem.read32 advanced.pc := rfl
      simpa only [Arm64.Program.fetchMem,
        show masked.pc = advanced.pc from rfl, execEq, value] using scopedFetch
    have protects : ProtectedAccesses scope.protected i s := by
      intro a present j hj
      cases writes : a.write
      · exact observed.1 _ (.inr ⟨a, present, writes, j, hj, rfl⟩)
      · exact .inr (observed.2.1 _ ⟨a, present, writes, j, hj, rfl⟩)
    obtain ⟨nextCPU, nextCells, _⟩ :=
      linked_interleaves form scope.protected s masked scopedCPU scopedCells protects rest.running
    have scopedRunning : (execute i masked).status = .Running :=
      (congrArg Arm64.State.status nextCPU).symm.trans rest.running
    have executes := linked_view (admitted_operation form) policy advanced advancedGrants stable scopedRunning
    have sameCPU := nextCPU.trans ((congrArg CPUProjection executes).trans (viewCPU _))
    have sameCells : SameCellsOn scope.protected (execute i s).mem
        (memoryView policy (execute i advanced).mem) := by
      intro p held
      exact (nextCells p held).trans (congrArg (fun t : Arm64.State => t.mem.cells p) executes)
    have readable (p : Word) (read : advanced.mem.canRead p 1 = true) :
        (execute i advanced).mem.canRead p 1 = true := by
      exact decoded_keepsReadable [i] advanced p 1 (by simp [form]) read
    have nextGrants := permissionView_transport advancedGrants
      (fun p => (linked_keeps_permissions form advanced p).symm) readable
    obtain ⟨final, tail, finalCPU, finalCells, frame⟩ :=
      ih (permissions.transport (linked_keeps_permissions form s)) (tick + 1) _ sameCPU sameCells nextGrants
    have event := observation_of_cpu_projections i s advanced originalPC sameCPU
    have beforeObs : dataAccesses i s = dataAccesses i advanced := by
      exact congrArg InstructionObservation.accesses event
    have writes : ∀ a ∈ dataAccesses i advanced, a.write = true →
        ∀ j < a.bytes, scope.exclusive (a.address + BitVec.ofNat 64 j) := by
      intro a seen write j fits
      rw [← beforeObs] at seen
      exact observed.2.1 _ ⟨a, seen, write, j, fits, rfl⟩
    have safe := borrow_accesses_race_free _ _ _ observed (env.accesses tick actual trivial)
    have globals := (linked_interleaves form (fun _ => True) advanced advanced rfl
      (fun _ _ => rfl) (fun _ _ _ _ => trivial)
      ((congrArg Arm64.State.status sameCPU).symm.trans rest.running)).2.2
    rw [event] at safe ⊢
    refine ⟨final, .step form liveActual (by rwa [pc]) physicalFetch globals safe tail, finalCPU, finalCells, ?_⟩
    intro p shared outside
    exact (frame p shared outside).trans
      ((linked_frame (admitted_operation form) scope advanced writes p outside).trans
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

theorem native_observed_schedule {scope : BorrowScope} {s out : Arm64.State} {events}
    {policy : Address → Option Arm64.Perm}
    (stable : ∀ p, ∀ f ∈ policy p, f.lazyFree = false)
    (policyRights : ∀ mem, ScopedPermissions scope (memoryView policy mem))
    (path : LinkedReplay s events out) (permissions : ScopedPermissions scope s.mem)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (actual : Arm64.State)
    (projected : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem (memoryView policy actual.mem))
    (grants : PermissionView policy actual.mem)
    (abi : OrdinaryABI s out) :
    ∃ final, (∀ fpcr, FramedSchedule env tick ⟨actual, fpcr⟩ events ⟨final, fpcr⟩) ∧
      SameCellsOn scope.protected out.mem (memoryView policy final.mem) ∧ OrdinaryABI actual final ∧
      final.vregs = actual.vregs ∧
      (∀ p, scope.shared p → ¬ scope.exclusive p → final.mem.cells p = actual.mem.cells p) := by
  obtain ⟨final, steps, regs, same, frame⟩ :=
    scheduled_actual stable policyRights path permissions env tick actual projected cells grants
  exact ⟨final, framed_schedule steps, same, ordinary_abi_of_projection projected regs abi,
    schedule_keeps_vectors steps, frame⟩

end Crypto.SHA512OneShot.ARM64
