import Proofs.Ed25519PointEncode.ARM64PowerReplay

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_scoped restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

private theorem viewField (scope : BorrowScope) (s : State) (p : Word) :
    Crypto.Ed25519.FePow.ARM64.fieldAt (view scope s) p = Crypto.Ed25519.FePow.ARM64.fieldAt s p := by
  simp only [Crypto.Ed25519.FePow.ARM64.fieldAt, Crypto.X25519.Add.ARM64.readWords, view_mem, restricted_read64]

private theorem viewProjection (scope : BorrowScope) (s : State) :
    CPUProjection (view scope s) = CPUProjection s := by cases s; rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem realizePowerInBorrow {base : Word} (c : Crypto.Ed25519.FePow.ARM64.Call base)
    {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat)
    (read : ∀ p, (Crypto.Ed25519.FePow.ARM64.borrow base c.cpu).protected p → scope.protected p)
    (write : ∀ p, (Crypto.Ed25519.FePow.ARM64.borrow base c.cpu).exclusive p → scope.exclusive p)
    {endSmall : State} {seen : List InstructionObservation}
    (result : Crypto.Ed25519.FePow.ARM64.SerialResult c.restrict endSmall)
    (trace : LinkedExecution (Crypto.Ed25519.FePow.ARM64.imageAt base) c.restrict.cpu seen endSmall) :
    ∃ out, LinkedSchedule (Crypto.Ed25519.FePow.ARM64.imageAt base) env tick c.cpu seen out ∧
      Crypto.Ed25519.FePow.ARM64.ScheduledResult c out ∧
      (∀ p, scope.protected p → ¬(Crypto.Ed25519.FePow.ARM64.borrow base c.cpu).exclusive p →
        out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ seen, CallAccess scope (observedAccessEvent e) := by
  let small := c.restrict
  have held := trace.borrowed_accesses (view_scoped (Crypto.Ed25519.FePow.ARM64.borrow base c.cpu) c.cpu.mem)
  have owned : ∀ e ∈ seen, CallAccess scope (observedAccessEvent e) := by
    intro e present
    have a := held e present
    exact ⟨fun p h => read p (a.1 p h), fun p h => write p (a.2.1 p h), a.2.2⟩
  obtain ⟨serial, run, endpoint, unchanged⟩ := restore_linked_path trace c.cpu rfl
  obtain ⟨out, scheduled, cpu, memory⟩ := Crypto.Ed25519.FePow.ARM64.schedule_owned run env owned
    tick c.cpu rfl (fun _ _ => rfl)
  have smallCPU : CPUProjection endSmall = CPUProjection out := by
    rw [endpoint, viewProjection]
    exact cpu
  have exactValue := result.exact
  let addr := (Crypto.Ed25519.FePow.ARM64.outputArea c.cpu).base
  have equiv : Crypto.Ed25519.FePow.ARM64.fieldAt out addr =
      Crypto.Ed25519.FePow.ARM64.fieldAt endSmall addr := by
    rw [endpoint, viewField]
    apply Crypto.Ed25519.FePow.ARM64.field_eq_of_cells
    intro i
    exact (memory _ (read _ (.inr (.inr
      (caller_region_contains_offset _ c.outputValid i.val i.isLt))))).symm
  have folded : Crypto.Ed25519.FePow.ARM64.fieldAt out addr =
      Crypto.Ed25519.FePow.foldedReference
        (Crypto.Ed25519.FePow.ARM64.fieldAt c.cpu (Crypto.Ed25519.FePow.ARM64.inputArea c.cpu).base)
        (Crypto.Ed25519.FePow.ARM64.exponent c.cpu) := by
    rw [equiv]
    change Crypto.Ed25519.FePow.ARM64.fieldAt _ addr =
      Crypto.Ed25519.FePow.foldedReference (Crypto.Ed25519.FePow.ARM64.fieldAt (view _ c.cpu)
        (Crypto.Ed25519.FePow.ARM64.inputArea c.cpu).base)
        (Crypto.Ed25519.FePow.ARM64.fieldAt (view _ c.cpu) (Crypto.Ed25519.FePow.ARM64.exponentArea c.cpu).base) at exactValue
    simpa only [viewField] using exactValue
  have frame : ∀ p, scope.protected p → ¬(Crypto.Ed25519.FePow.ARM64.borrow base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p :=
    fun p hp outside => (memory p hp).symm.trans (unchanged p outside)
  refine ⟨out, scheduled, ?_, frame, owned⟩
  refine {
    exact := folded
    residue := ?_
    returns := (congrArg State.pc smallCPU).symm.trans result.pc
    active := (congrArg State.status smallCPU).symm.trans result.running
    success := ?_
    abi := modeled_abi_of_projection c.cpu small.cpu _ out (viewProjection _ _) smallCPU
      (Crypto.Ed25519.FePow.ARM64.serial_abi small trace result)
    frame := fun p hp outsideStack outsideOutput =>
      frame p (read p hp) (fun h => h.elim outsideStack outsideOutput)
  }
  · rw [folded]
    exact Crypto.Ed25519.FePow.foldedReference_rfc _ _ c.exponentFits
  · rw [← projection_read64 out, ← smallCPU, projection_read64]
    exact result.success

theorem runPowerInBorrow {base : Word} (c : Crypto.Ed25519.FePow.ARM64.Call base)
    {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat)
    (read : ∀ p, (Crypto.Ed25519.FePow.ARM64.borrow base c.cpu).protected p → scope.protected p)
    (write : ∀ p, (Crypto.Ed25519.FePow.ARM64.borrow base c.cpu).exclusive p → scope.exclusive p) :
    ∃ out seen, LinkedSchedule (Crypto.Ed25519.FePow.ARM64.imageAt base) env tick c.cpu seen out ∧
      seen.length ≤ Crypto.Ed25519.FePow.ARM64.instructionBound ∧
      Crypto.Ed25519.FePow.ARM64.ScheduledResult c out ∧
      (∀ p, scope.protected p → ¬(Crypto.Ed25519.FePow.ARM64.borrow base c.cpu).exclusive p →
        out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ seen, CallAccess scope (observedAccessEvent e) := by
  have result := Crypto.Ed25519.FePow.ARM64.serial_result c.restrict
  obtain ⟨seen, trace, bound⟩ := result.bounded
  obtain ⟨out, scheduled, value, frame, owned⟩ :=
    realizePowerInBorrow c env tick read write result trace
  exact ⟨out, seen, scheduled, bound, value, frame, owned⟩

theorem runEncoderPower {base : Word} (c : Invocation base)
    (env : BorrowEnvironment (borrow base c.cpu) (fun _ => True)) (tick : Nat) :
    ∃ out seen, LinkedSchedule (Crypto.Ed25519.FePow.ARM64.imageAt (powerRegion base).base)
      env tick (powerEntry c.cpu) seen out ∧
      seen.length ≤ Crypto.Ed25519.FePow.ARM64.instructionBound ∧
      Crypto.Ed25519.FePow.ARM64.ScheduledResult (childPower c) out ∧
      (∀ p, (borrow base c.cpu).protected p →
        ¬(Crypto.Ed25519.FePow.ARM64.borrow (powerRegion base).base (powerEntry c.cpu)).exclusive p →
        out.mem.cells p = (powerEntry c.cpu).mem.cells p) ∧
      ∀ e ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent e) :=
  runPowerInBorrow (childPower c) env tick (powerScopeInside c).1 (powerScopeInside c).2

end Crypto.Ed25519.PointEncode.ARM64
