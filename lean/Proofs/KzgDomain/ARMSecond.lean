import Proofs.KzgDomain.ARMBridge

set_option autoImplicit false

namespace Crypto.Kzg.Domain.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn
  observedAccessEvent codeLoaded_of_cells caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.ARM64 (ScheduledExecution)

theorem FirstCall.current_view {base : Word} {s entry middle : State} {c : Invocation base s}
    {env : BorrowEnvironment (scope base s) (fun _ => True)} {before roots : List InstructionObservation}
    (done : FirstCall c env before roots entry middle) :
    SameCellsOn (scope base s).protected (borrowedState (scope base s) middle).mem middle.mem := by
  apply borrowed_cells
  intro p held noWrite
  have saved := schedule_permissions done.full_prefix p held
  change (((middle.mem.perm p).w && !(middle.mem.perm p).x) = false)
  rw [saved]
  cases granted : ((s.mem.perm p).w && !(s.mem.perm p).x)
  · rfl
  · exact (noWrite (c.permissions.write p granted)).elim

theorem FirstCall.serial_wrapper {base : Word} {s entry middle : State} {c : Invocation base s}
    {env : BorrowEnvironment (scope base s) (fun _ => True)} {before roots : List InstructionObservation}
    (done : FirstCall c env before roots entry middle) :
    ∃ obs, obs.length = 4 ∧ Crypto.ARM64.Linked.LinkedExecution (imageAt base) (borrowedState (scope base s) middle)
      obs (reversalEntry base (borrowedState (scope base s) middle)) ∧
      obs = reversalWrapperTrace base middle.sp := by
  let viewed := borrowedState (scope base s) middle
  have loaded : (imageAt base .domain).CodeLoaded viewed.mem := by
    apply codeLoaded_of_cells done.wrapper_code
    intro i inside
    apply done.current_view
    refine .inl ⟨codeRegion base, List.mem_cons_self, ?_⟩
    exact caller_region_contains_offset _ (c.fixedValid _ List.mem_cons_self) i inside
  obtain ⟨obs, count, replay, trace⟩ := reversal_path (s := viewed) done.before_reversal.pc loaded done.before_reversal.live
  exact ⟨obs, count, replay, trace.trans (reversal_trace_exact (s := viewed) done.before_reversal.pc)⟩

theorem reversal_parent_scope {base : Word} {s middle : State} (c : Invocation base s)
    (ready : BeforeReversal base s middle) :
    Crypto.KzgBitReversal.ARM64.scope (reversalBase base) (c.native_reversal ready).array = reversalScope base s := by
  have dest : ((c.native_reversal ready).cpu.readReg64 .x0) = s.readReg64 .x0 :=
    (reversal_entry_args base middle).2.2.1.trans ready.destination
  change Crypto.KzgBitReversal.ARM64.scope (reversalBase base)
    (arena ((c.native_reversal ready).cpu.readReg64 .x0) 12 32) = reversalScope base s
  rw [dest]
  rfl

theorem reversal_share {base : Word} {s middle : State} (c : Invocation base s) (ready : BeforeReversal base s middle) :
    ∀ p, (Crypto.KzgBitReversal.ARM64.scope (reversalBase base) (c.native_reversal ready).array).shared p →
      (scope base s).shared p := by
  rw [reversal_parent_scope c ready]
  exact fun p hit => ⟨_, c.reversal_region, hit⟩

theorem reversal_use {base : Word} {s middle : State} (c : Invocation base s) (ready : BeforeReversal base s middle) :
    ∀ p, (Crypto.KzgBitReversal.ARM64.scope (reversalBase base) (c.native_reversal ready).array).exclusive p →
      (scope base s).exclusive p := by
  rw [reversal_parent_scope c ready]
  exact fun _ hit => .inr hit

structure SecondCall {base : Word} {s middle : State} (c : Invocation base s) (ready : BeforeReversal base s middle)
    (env : BorrowEnvironment (scope base s) (fun _ => True)) (tick : Nat)
    (callObs reverseObs : List InstructionObservation) (entered out : State) : Prop where
  wrapper : LinkedSchedule (imageAt base) env tick middle callObs entered
  wrapperAccess : ∀ e ∈ callObs, CallAccess (scope base s) (observedAccessEvent e)
  cells : SameCellsOn (scope base s).protected middle.mem entered.mem
  reverse :
    ScheduledExecution (imageAt base .reversal)
      (narrow env (Crypto.KzgBitReversal.ARM64.scope (reversalBase base) (c.native_reversal ready).array)
        (reversal_share c ready) (reversal_use c ready)) (tick + callObs.length) entered reverseObs out
  result : Crypto.KzgBitReversal.ARM64.Result (c.native_reversal ready) out
  reverseAccess : ∀ e ∈ reverseObs,
    CallAccess (Crypto.KzgBitReversal.ARM64.scope (reversalBase base) (c.native_reversal ready).array) (observedAccessEvent e)
  reverseTrace : reverseObs = Crypto.KzgBitReversal.ARM64.invocationTrace (reversalBase base)
    (localStack s) (s.readReg64 .x0) (base + 0x38#64) 12 32
  wrapperTrace : callObs = reversalWrapperTrace base middle.sp
  wrapperSteps : callObs.length = 4
  reverseSteps : reverseObs.length ≤ Crypto.KzgBitReversal.ARM64.stepBound 12 32

theorem FirstCall.second_call {base : Word} {s entry middle : State} {c : Invocation base s}
    {env : BorrowEnvironment (scope base s) (fun _ => True)} {before roots : List InstructionObservation}
    (done : FirstCall c env before roots entry middle) :
    ∃ callObs reverseObs entered out,
      SecondCall c done.before_reversal env (before ++ roots).length callObs reverseObs entered out := by
  let native := c.native_reversal done.before_reversal
  let tick := (before ++ roots).length
  obtain ⟨callObs, count, replay, trace⟩ := done.serial_wrapper
  have permission := borrowed_permissions (scope base s) middle.mem
  obtain ⟨entered, scheduled, cpu, cells⟩ := replay.scheduled env permission tick middle rfl done.current_view
  have physical : SameCellsOn (scope base s).protected middle.mem entered.mem := by
    intro p held
    have unchanged := (reversal_entry_args base (borrowedState (scope base s) middle)).2.2.2.2.2.2.2
    exact (done.current_view p held).symm.trans
      ((congrArg (fun m : Memory => m.cells p) unchanged).symm.trans (cells p held))
  have nativeCPU : CPUProjection native.cpu = CPUProjection entered := cpu
  have nativeCells : SameCellsOn
      (Crypto.KzgBitReversal.ARM64.scope (reversalBase base) native.array).protected native.cpu.mem entered.mem := by
    intro p hit
    have agreed := c.reversal_view_agrees done.before_reversal
    have inScope := hit.elim (fun h => Or.inl (reversal_share c done.before_reversal p h))
      (fun h => Or.inr (reversal_use c done.before_reversal p h))
    have projected : (reversalScope base s).protected p := (reversal_parent_scope c done.before_reversal) ▸ hit
    have unchanged := (reversal_entry_args base middle).2.2.2.2.2.2.2
    exact (agreed p projected).trans ((congrArg (fun m : Memory => m.cells p) unchanged).trans (physical p inScope))
  obtain ⟨out, revObs, ran, bound, result, publicReverse, access⟩ :=
    run_reversal native env (reversal_share c done.before_reversal) (reversal_use c done.before_reversal)
      (tick + callObs.length) entered nativeCPU nativeCells
  have args := reversal_entry_args base middle
  change revObs = Crypto.KzgBitReversal.ARM64.invocationTrace (reversalEntry base middle).pc
    (reversalEntry base middle).sp ((reversalEntry base middle).readReg64 .x0)
    ((reversalEntry base middle).readReg64 .lr) 12 32 at publicReverse
  rw [args.1, args.2.1, args.2.2.1, args.2.2.2.2.2.1, done.before_reversal.stack,
    done.before_reversal.destination] at publicReverse
  exact ⟨callObs, revObs, entered, out, scheduled, replay.borrowed_accesses permission, physical,
    ran, result, access, publicReverse, trace, count, bound⟩

end Crypto.Kzg.Domain.ARM64
