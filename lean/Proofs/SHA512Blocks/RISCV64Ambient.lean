import Proofs.Ed25519PublicKey.RISCV64BorrowedSail
import Proofs.BlsFpSqrt.RISCVStandardViewOps

namespace Crypto.Ed25519.PublicKey.RISCV64

open LeanRV64D (instruction)
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow within_scope)
open Crypto.BlsFpSqrt.ARM64.Restricted
open Crypto.X25519.Invert.RISCV64 (operands_retire)

private theorem ambient_retire {m : Machine} {s : CPU} {ast : instruction} {op : NativeOp}
    (board : ScalarBoard m) (state : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : op.valid = true) (mem : OperandMemory s (op.accesses s))
    (project : nativeInstruction (op.width, ast) = some op) :
    RetiresTo m op.width ast (op.step s) := by
  unfold nativeInstruction at project
  split at project
  next imm src dst astShape =>
    have shape := Option.some.inj project
    subst op
    cases src
    cases dst
    dsimp only at astShape
    rw [astShape]
    exact or_immediate_retires m s state _ _ _
  next notOri =>
    cases op with
    | orImmediate dst src imm =>
      cases parsed : Crypto.X25519.Invert.RISCV64.instruction (4, ast) <;>
        simp [NativeOp.width, parsed] at project
    | core op =>
      cases parsed : Crypto.X25519.Invert.RISCV64.instruction (op.width, ast) with
      | none => simp [NativeOp.width, parsed] at project
      | some found =>
        have one : found = op := by simpa [NativeOp.width, parsed] using project
        rw [one] at parsed
        exact operands_retire board state even legal mem parsed

private theorem native_view_step (scope : BorrowScope) (op : NativeOp) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  cases op with
  | orImmediate => rfl
  | core op =>
    cases op with
    | shiftRight => rfl
    | core op => exact Crypto.BlsFpSqrt.RISCV64.ViewOps.step_view scope op s

private theorem native_view_accesses (scope : BorrowScope) (op : NativeOp) (s : CPU) :
    op.accesses (view scope s) = op.accesses s :=
  op.accesses_agree (P := fun _ => False) ⟨rfl, rfl, fun _ h => h.elim⟩

private theorem native_frame (scope : BorrowScope) (op : NativeOp) (s : CPU)
    (granted : ∀ a ∈ op.accesses s, Crypto.Baseline.CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | orImmediate => rfl
  | core op =>
    cases op with
    | shiftRight => rfl
    | core op => exact Crypto.BlsFpSqrt.RISCV64.ViewOps.op_frame scope s op granted p outside

private theorem restricted_instructionBits (scope : BorrowScope) (s : CPU) :
    instructionBits (view scope s).mem s.pc = instructionBits s.mem s.pc := by
  simp only [instructionBits, Crypto.BlsFpSqrt.RISCV64.ViewOps.view_mem, restricted_read32,
    Arm64.Memory.read16, restricted_read8]

private theorem ambient_access (scope : BorrowScope) (s : CPU) (a : Access)
    (granted : a.permitted (view scope s).mem = true) : a.permitted s.mem = true := by
  have right := permitted_access_borrow (restricted_scope scope s.mem) a granted
  cases a with
  | fetch addr n =>
    have eq : (restrictMem scope s.mem).canExec addr n = s.mem.canExec addr n :=
      restricted_exec (fun j hj => right.1 _ ⟨j, hj, rfl⟩)
    simpa only [Access.permitted, Crypto.BlsFpSqrt.RISCV64.ViewOps.view_mem, eq] using granted
  | read addr w =>
    have eq : (restrictMem scope s.mem).canRead addr w.bytes = s.mem.canRead addr w.bytes :=
      restricted_read (fun j hj => right.1 _ ⟨j, hj, rfl⟩)
    simpa only [Access.permitted, Crypto.BlsFpSqrt.RISCV64.ViewOps.view_mem, eq] using granted
  | write addr w =>
    have eq : (restrictMem scope s.mem).canWrite addr w.bytes = s.mem.canWrite addr w.bytes :=
      restricted_write (fun j hj => right.2.1 _ ⟨j, hj, rfl⟩)
    simpa only [Access.permitted, Crypto.BlsFpSqrt.RISCV64.ViewOps.view_mem, eq] using granted


set_option maxRecDepth 8192 in
theorem BorrowedSailTrace.scheduleAmbient {scope : BorrowScope} {s out events}
    (path : BorrowedSailTrace scope.protected s events out)
    (env : MemorySchedule scope.protected) (tick : Nat) (actual : CPU)
    (same : BorrowAgreement scope.protected s (view scope actual))
    (m : Machine) (board : ScalarBoard m) (state : StateAgrees m actual) :
    ∃ next final, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env
      tick m actual events next final ∧ StateAgrees next final ∧
      BorrowAgreement scope.protected out (view scope final) ∧ SystemRegistersAgree m next ∧
      (∀ p, scope.shared p → ¬scope.exclusive p → final.mem.cells p = actual.mem.cells p) := by
  induction path generalizing tick actual m with
  | nil => exact ⟨m, actual, .nil _ _ _, state, same, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | @step s out op events proof rest ih =>
    let cur := actual.write (env.advance tick actual)
    let resumed := resumeRAM m cur.mem
    have masked : BorrowAgreement scope.protected (view scope actual) (view scope cur) := by
      refine ⟨rfl, rfl, ?_⟩
      intro p held
      change (restrictMem scope actual.mem).cells p = (restrictMem scope cur.mem).cells p
      unfold restrictMem
      exact congrArg (Option.map fun (perm, byte) => (restrictPerm scope p perm, byte))
        (env.preserves tick actual p held)
    have agree := same.trans masked
    have current := proof.transport agree
    have fetch : FetchPlacement cur.mem cur.pc := by
      rcases current.fetch with ⟨even, window, exec⟩
      exact ⟨even, window, (restricted_exec current.code).symm.trans exec⟩
    have observed := op.accesses_agree agree
    rw [native_view_accesses] at observed
    have rights : (op.accesses cur).all (Access.permitted (view scope cur).mem) = true := by
      rw [← native_view_accesses]
      exact current.permitted.permitted
    have mem : OperandMemory cur (op.accesses cur) := by
      refine ⟨List.all_eq_true.mpr (fun a hit => ambient_access scope cur a (List.all_eq_true.mp rights a hit)), ?_⟩
      rw [← native_view_accesses]
      exact current.permitted.placed
    have board' : ScalarBoard resumed := board.replaceRAM _
    have state' : StateAgrees resumed cur := resumeRAM_registers m actual _ state.regs
    obtain ⟨ast, decode, project⟩ := current.decoded resumed board'.decode
    have decode' : decodeFetched resumed (instructionBits cur.mem cur.pc) = some (op.width, .ok ast resumed) := by
      change decodeFetched resumed (instructionBits (view scope cur).mem cur.pc) = _ at decode
      rw [restricted_instructionBits] at decode
      exact decode
    obtain ⟨after, retire, next, stable⟩ := ambient_retire board' state' fetch.1 current.valid mem project
    have step := stepScalar_of_fetch (board'.fetch state'.regs.pc state'.ram fetch) decode' board'.compressed retire
    have afterAgree := op.step_agrees agree proof.within
    rw [native_view_step] at afterAgree
    obtain ⟨result, final, schedule, relation, cells, system, shared⟩ :=
      ih (tick + 1) (op.step cur) afterAgree after (board'.of_system stable) next
    have run := OpSchedule.cons (env := env) (tick := tick) (s := actual) decode' project step schedule
    rw [← observed] at run
    have resumedRegisters : SystemRegistersAgree m resumed := fun _ _ => rfl
    refine ⟨result, final, run, relation, cells, resumedRegisters.trans (stable.trans system), ?_⟩
    intro p held outside
    exact (shared p held outside).trans ((native_frame scope op cur
      (fun a hit => permitted_access_borrow (restricted_scope _ _) _ (List.all_eq_true.mp rights a hit))
      p outside).trans (env.preserves tick actual p (.inl held)).symm)

/-- Restore the ambient memory grants for a checked subcall while preserving its
    exact trace and narrow memory view. No grant outside the trace is needed. -/
theorem BorrowedSailTrace.liftView {scope : BorrowScope} {Q : Addr → Prop}
    {s out : CPU} {events}
    (path : BorrowedSailTrace scope.protected (view scope s) events out)
    (subset : ∀ p, scope.protected p → Q p) :
    ∃ physical, BorrowedSailTrace Q s events physical ∧ out = view scope physical ∧
      ∀ p, ¬scope.exclusive p → physical.mem.cells p = s.mem.cells p := by
  have lift {before : CPU} {op : NativeOp} (head : BorrowedInstruction scope.protected (view scope before) (op := op)) :
      BorrowedInstruction Q before op := by
    have access := native_view_accesses scope op before
    have code (j : Nat) (fit : j < 4) : scope.protected (before.pc + BitVec.ofNat 64 j) := head.code j fit
    refine ⟨fun j fit => subset _ (code j fit), ⟨head.fetch.1, head.fetch.2.1, ?_⟩,
      ?_, ⟨?_, ?_⟩, ?_, head.valid⟩
    · exact (restricted_exec code).symm ▸ head.fetch.2.2
    · rw [← restricted_instructionBits scope before]
      exact head.decoded
    · apply List.all_eq_true.mpr
      intro a member
      exact ambient_access scope before a (List.all_eq_true.mp head.permitted.permitted _ (access ▸ member))
    · rw [← access]
      exact head.permitted.placed
    · intro a member j fit
      exact subset _ (head.within a (access ▸ member) j fit)
  generalize startEq : view scope s = start at path
  induction path generalizing s with
  | nil =>
    exact ⟨s, .nil _, startEq.symm, fun _ _ => rfl⟩
  | @step v out op events head tail ih =>
    subst v
    obtain ⟨done, after, result, frame⟩ := ih (s := op.step s) (native_view_step scope op s).symm
    refine ⟨done, (native_view_accesses scope op s).symm ▸ .step (lift head) after, result, ?_⟩
    intro p outside
    refine (frame p outside).trans (native_frame scope op s ?_ p outside)
    intro a visited
    have seen : a ∈ op.accesses (view scope s) := (native_view_accesses scope op s).symm ▸ visited
    exact permitted_access_borrow (restricted_scope scope s.mem) a
      (List.all_eq_true.mp head.permitted.permitted a seen)


end Crypto.Ed25519.PublicKey.RISCV64
