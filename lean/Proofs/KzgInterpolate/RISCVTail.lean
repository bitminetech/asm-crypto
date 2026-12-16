import Proofs.KzgInterpolate.RISCVTransition
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
namespace Crypto.Kzg.Interpolate.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Width Access memoryEvent MemorySchedule)
open Crypto.RISCV64.SailPort (Machine StateAgrees ScalarBoard SystemRegistersAgree)
open Crypto.Kzg.Domain.Qualified.Borrowing (read_byte_of_cell write_byte_of_cell)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
attribute [local irreducible] Crypto.Kzg.FrPow.RISCV64.serial

variable {base : Addr} {s u v : CPU} {c : Invocation base s} {env : FullEnvironment base s}
  {tick : Nat} {m n : Machine} {es : List (List Access)}

theorem Result.invert (h : Result base s u) (c : Invocation base s) (env : Environment base s)
    (tick : Nat) (board : ScalarBoard m) (alive : StateAgrees m u) :
    ∃ n v, Transition c env tick m u (invertTrace base) n v ∧ InverseEntry base s v := by
  have fixed (p : Addr) (hit : (scope base s).shared p) : u.mem.cells p = s.mem.cells p := by
    apply h.unchanged p (.inl hit)
    rintro (f | a | d)
    · exact c.stackFixed p f hit
    · exact c.tableFixed p a hit
    · exact c.polyFixed p d hit
  obtain ⟨n,v,t,pc,link,sp,src,dst,vals,roots⟩ := c.invert_transition env tick
    (fun p hit => fixed p (static_held hit)) board alive h.pc
  refine ⟨n,v,t,pc,sp.trans h.stack,src.trans h.shift,dst.trans (congrArg (· + 2048#64) h.roots),
    vals.trans h.dest,roots.trans h.roots,?_,link,
    fun p hit => (t.cells p (.inl hit)).trans (fixed p hit),?_,?_⟩
  · exact answer_of_cells c.polyValid c.tableValid h.value.coefficients h.value.roots
      (fun p hit => t.cells p (.inr (.inr hit.symm)))
  · exact fun p hit grant => (read_byte_of_cell (t.cells p hit)).trans (h.read p hit grant)
  · exact fun p hit grant => (write_byte_of_cell (t.cells p hit)).trans (h.write p hit grant)

theorem inv_permissions {P : Addr → Prop} {schedule : MemorySchedule P}
    (path : FrPow.RISCV64.SailRun schedule tick m u es n v)
    (a : Access) (within : a.Within P) (grant : a.permitted u.mem = true) : a.permitted v.mem = true := by
  induction path with
  | nil => exact grant
  | @cons t _ _ _ before _ op _ _ _ _ _ _ ih =>
    apply ih
    have eq := a.permitted_agrees before.mem (schedule.advance t before) _ (schedule.preserves t before) within
    have ok : a.permitted (before.write (schedule.advance t before)).mem = true := eq ▸ grant
    cases op
    · exact Crypto.AES128CTR.RISCV64.Op.permitted_after _ _ a ok
    · exact ok

theorem Inverting.Run.enter_shift {a : Inverting c env u tick m} (run : a.Run es n v) :
    ∃ l w, Transition c env.toEnvironment (tick + es.length) n v (shiftTrace base) l w ∧
      ShiftEntry base s w := by
  have ret := BatchInverse.RISCV64.Inversion.returned a.child
  have reg (i : Reg) : v.reg i = (FrPow.RISCV64.serial a.child.child.cpu).reg i := by
    unfold CPU.reg
    rw [run.agree.registers]
  have pc := run.agree.pc.symm.trans (ret.pc.trans a.h.link)
  obtain ⟨l,w,t,edge,link,sp,vals,count,source⟩ := c.shift_transition env.toEnvironment (tick + es.length)
    (fun _ hit => run.fixed a hit) (a.board.of_system run.system) run.state pc
  have fixed (p : Addr) (hit : staticRegion base s p) : w.mem.cells p = s.mem.cells p :=
    (t.cells p (.inl (static_held hit))).trans (run.fixed a hit)
  have x := run.scaled a
  refine ⟨l,w,t,edge,sp.trans ((reg _).trans (ret.stack.trans a.h.stack)),
    vals.trans ((reg _).trans (ret.dest.trans a.h.vals)),count,
    source.trans (congrArg (· + 2048#64) ((reg _).trans (ret.source.trans a.h.roots))),
    ⟨?_,?_⟩,?_,a.basis.aligned,link,fun r k p h => fixed p (immutable_hit (suffix_immutable k) h),?_,?_⟩
  · exact answer_of_cells c.polyValid c.tableValid x.coefficients x.roots
      (fun p hit => t.cells p (.inr (.inr hit.symm)))
  · exact (factor_kept (c.poolValid _ factor_listed) (by rfl)
      (fun p h => t.cells p (slot_held h))).trans x.factor
  · apply Eq.trans _ c.reverseOrder
    apply read64_eq_of_cells
    intro j
    exact fixed _ (immutable_hit (r := orderRegion base) (by simp [immutable,orderRegion])
      (caller_region_contains_offset _ (c.poolValid _ order_listed) _ j.isLt))
  · intro p held ok
    have inside : (Access.read p .byte).Within (fullScope base s).protected := by
      intro i hi
      have z : i = 0 := by change i < 1 at hi; omega
      simpa [z] using (promoted_held (k := inverseSlot s) held)
    have grant : (Access.read p .byte).permitted u.mem = true := by
      simpa [Access.permitted,Width.bytes,Nat.mod_one] using a.h.read p held ok
    rw [read_byte_of_cell (t.cells p held)]
    simpa [Access.permitted,Width.bytes,Nat.mod_one] using inv_permissions run.path _ inside grant
  · intro p held ok
    have inside : (Access.write p .byte).Within (fullScope base s).protected := by
      intro i hi
      have z : i = 0 := by change i < 1 at hi; omega
      simpa [z] using (promoted_held (k := inverseSlot s) held)
    have grant : (Access.write p .byte).permitted u.mem = true := by
      simpa [Access.permitted,Width.bytes,Nat.mod_one] using a.h.write p held ok
    rw [write_byte_of_cell (t.cells p held)]
    simpa [Access.permitted,Width.bytes,Nat.mod_one] using inv_permissions run.path _ inside grant

end Crypto.Kzg.Interpolate.RISCV64
