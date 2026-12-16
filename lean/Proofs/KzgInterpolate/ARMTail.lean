import Proofs.KzgInterpolate.ARMSuffix
import Proofs.KzgInterpolate.ARMPrefix
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
namespace Crypto.Kzg.Interpolate.ARM64
open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (CPUProjection InstructionObservation observedAccessEvent projection_read64
  caller_region_contains_offset codeLoaded_of_cells SameCellsOn)
open Crypto.ARM64.Linked (LinkedSchedule LinkedExecution)
open Crypto.Kzg.Domain.Qualified.ARM64 (schedule_permissions schedule_readable)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

variable {base : Word} {s u v w : State} {env : FullEnvironment base s}
  {c : Invocation base s} {tick : Nat} {m : BitVec 32}
  {es : List InstructionObservation}

structure Transition {base : Word} {s : State} (c : Invocation base s) (env : FullEnvironment base s)
    (tick : Nat) (u : State) (es : List InstructionObservation) (v : State) : Prop where
  path : LinkedSchedule (imageAt base) env.restrict tick u es v
  access : ∀ e ∈ es, CallAccess (scope base s) (observedAccessEvent e)
  platform : FixedCPU u v
  cells : ∀ p, (scope base s).protected p → v.mem.cells p = u.mem.cells p

private theorem project {u v : State} (same : CPUProjection u = CPUProjection v) :
    v.pc = u.pc ∧ v.sp = u.sp ∧ v.status = u.status ∧
      ∀ r, v.readReg64 r = u.readReg64 r := by
  refine ⟨(congrArg State.pc same).symm,(congrArg State.sp same).symm,
    (congrArg State.status same).symm,?_⟩
  intro r
  simpa only [projection_read64] using (congrArg (·.readReg64 r) same).symm

private theorem invert_fixed (base : Word) (u : State) : FixedCPU u (invertEntry base u) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem Result.invert (h : Result base s u) (c : Invocation base s) (env : FullEnvironment base s)
    (tick : Nat) :
    ∃ v, Transition c env tick u (invertWrapperTrace base (localStack s)) v ∧ InverseEntry base s v := by
  have loaded : (imageAt base .wrapper).CodeLoaded u.mem := by
    apply codeLoaded_of_cells (c.code .wrapper)
    intro i hi
    have l : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    exact h.fixed _ l _ (caller_region_contains_offset _ (c.fixedValid _ l) _ hi)
  obtain ⟨obs,_,path,trace⟩ := invert_path h.pc loaded h.live
  rw [trace,invert_trace_exact h.pc,h.ready.stack] at path
  change LinkedExecution (imageAt base) u _ (invertEntry base u) at path
  have safe := invert_wrapper_owned c (localStack s)
  obtain ⟨v,ran,cpu,keep⟩ := path.scheduled_owned env.restrict safe tick u rfl (fun _ _ => rfl)
  have t : Transition c env tick u (invertWrapperTrace base (localStack s)) v :=
    ⟨ran,safe,(invert_fixed base u).trans (FixedCPU.of_projection cpu),fun p hit => (keep p hit).symm⟩
  obtain ⟨pc,sp,live,reg⟩ := project cpu
  refine ⟨v,t,pc,sp.trans h.ready.stack,(reg _).trans h.shift,(reg _).trans ?_,
    (reg _).trans h.destination,(reg _).trans h.roots,?_,reg _,live.trans h.live,?_,?_,?_⟩
  · exact congrArg (· + 2048#64) h.roots
  · exact answer_of_cells c.polyValid c.tableValid h.value.coefficients h.value.roots
      (fun p hit => t.cells p (.inr (.inr hit.symm)))
  · rintro p ⟨r,l,hit⟩
    exact (t.cells p (.inl ⟨r,l,hit⟩)).trans (h.fixed r l p hit)
  · exact fun p hit grant => schedule_readable ran p hit (h.read p hit grant)
  · exact fun p hit => (schedule_permissions ran p hit).trans (h.perm p hit)

private theorem shift_fixed (base : Word) (u : State) : FixedCPU u (shiftEntry base u) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem Inverting.Run.enter_shift {a : Inverting c env u tick m} (run : a.Run es v) :
    ∃ w, Transition c env (tick + es.length) v (shiftWrapperTrace base (localStack s)) w ∧
      ShiftEntry base s w := by
  have loaded : (imageAt base .wrapper).CodeLoaded v.mem := by
    apply codeLoaded_of_cells (c.code .wrapper)
    intro i hi
    have l : codeRegion base ∈ immutable base s := List.mem_cons_self
    exact run.fixed a ⟨_,l,caller_region_contains_offset _ (c.fixedValid _ (immutable_list l)) _ hi⟩
  obtain ⟨obs,_,path,trace⟩ := shift_path run.pc loaded run.live
  rw [trace,shift_trace_exact run.pc,run.stack] at path
  change LinkedExecution (imageAt base) v _ (shiftEntry base v) at path
  have safe := shift_wrapper_owned c (localStack s)
  obtain ⟨w,ran,cpu,keep⟩ := path.scheduled_owned env.restrict safe (tick + es.length) v rfl (fun _ _ => rfl)
  have t : Transition c env (tick + es.length) v (shiftWrapperTrace base (localStack s)) w :=
    ⟨ran,safe,(shift_fixed base v).trans (FixedCPU.of_projection cpu),fun p hit => (keep p hit).symm⟩
  have fixed (p : Word) (hit : staticRegion base s p) : w.mem.cells p = s.mem.cells p :=
    (t.cells p (.inl (static_held hit))).trans (run.fixed a hit)
  obtain ⟨pc,sp,live,reg⟩ := project cpu
  refine ⟨w,t,pc,sp.trans run.stack,(reg _).trans run.vals,(reg _).trans ?_,(reg _).trans ?_,?_,?_,
    a.basis.aligned,reg _,live.trans run.live,fun r l p h => fixed _ ⟨_,suffix_immutable l,h⟩,?_,?_⟩
  · change inputAddress (v.pc - 100#64) arm64ReversalOrderDelta = inputAddress base arm64ReversalOrderDelta
    rw [run.pc,BitVec.add_sub_cancel]
  · exact congrArg (· + 2048#64) run.roots
  · have x := run.scaled a
    exact ⟨answer_of_cells c.polyValid c.tableValid x.coefficients x.roots
      (fun p hit => t.cells p (.inr (.inr hit.symm))),
      (factor_kept (c.fixedValid _ factor_listed) (by rfl) (fun p h => t.cells p (slot_held h))).trans x.factor⟩
  · apply Eq.trans _ c.reversalOrder
    apply read64_eq_of_cells
    intro j
    exact fixed _ ⟨input base arm64ReversalOrderDelta, by simp [immutable],
      caller_region_contains_offset _ (c.fixedValid _ order_listed) _ j.isLt⟩
  · exact fun p hit grant => schedule_readable ran p hit
      (schedule_readable run.path p (promoted_held hit) (a.h.read p hit grant))
  · exact fun p hit => (schedule_permissions ran p hit).trans
      ((schedule_permissions run.path p (promoted_held hit)).trans (a.h.perm p hit))

end Crypto.Kzg.Interpolate.ARM64
