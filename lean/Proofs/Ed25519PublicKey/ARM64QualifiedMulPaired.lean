import Proofs.Ed25519PublicKey.ARM64QualifiedPoints

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view_reg view_sp view_scoped restore_linked_path)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open PointMul.ARM64 (Invocation ActualResult SerialResult SamePublic viewProjection viewPoint viewScalar
  inputPoint inputScalar outputPoint scalarAt image modeledABI keepPoint loopTraceEqual startTrace outputTrace returnTrace)

set_option maxHeartbeats 2500000 in
private theorem mulResultFromTrace {base : Word} (c : Invocation base)
    (env : BorrowEnvironment (PointMul.ARM64.borrow base c.cpu) (fun _ => True))
    {events : List InstructionObservation} {small : State}
    (run : LinkedExecution (image base) c.clipped.cpu events small)
    (claim : SerialResult base c.clipped small) :
    ∃ out, Crypto.ARM64.Linked.LinkedSchedule (image base) env 0 c.cpu events out ∧
      ActualResult c out ∧ ∀ ev ∈ events, CallAccess (PointMul.ARM64.borrow base c.cpu) (observedAccessEvent ev) := by
  have smallABI := modeledABI run claim.returns
  have owned := run.borrowed_accesses (view_scoped (PointMul.ARM64.borrow base c.cpu) c.cpu.mem)
  obtain ⟨serial, path, endpoint, outside⟩ := restore_linked_path run c.cpu rfl
  obtain ⟨out, scheduled, registers, cells⟩ := path.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  have sameCPU : CPUProjection small = CPUProjection out := by rw [endpoint, viewProjection, registers]
  have regs (r : Reg) : out.readReg64 r = small.readReg64 r := by
    rw [← projection_read64 out, ← sameCPU, projection_read64]
  have tag : ∀ r, c.clipped.cpu.readReg64 r = c.cpu.readReg64 r := view_reg _ _
  have abi : ModeledCPUABI c.cpu out := by
    refine ⟨?_, (congrArg State.sp sameCPU).symm.trans smallABI.stack,
      (congrArg State.vregs sameCPU).symm.trans smallABI.vectors, (congrArg State.fpsr sameCPU).symm.trans smallABI.fpsr,
      (congrArg State.tpidrEl0 sameCPU).symm.trans smallABI.threadPointer⟩
    funext i
    exact (regs _).trans ((congrFun smallABI.nonvolatile i).trans (tag _))
  have outBytes : pointAt small (outputPoint c.clipped.cpu).base = pointAt out (outputPoint c.cpu).base := by
    change pointAt small (c.clipped.cpu.readReg64 .x2) = _
    rw [tag, endpoint, viewPoint]
    apply keepPoint
    intro j
    exact cells _ (.inr (.inr (caller_region_contains_offset _ c.outputFits j.val j.isLt)))
  have inBytes : pointAt c.clipped.cpu (inputPoint c.clipped.cpu).base = pointAt c.cpu (inputPoint c.cpu).base := by
    change pointAt c.clipped.cpu (c.clipped.cpu.readReg64 .x1) = _
    rw [tag]
    exact viewPoint _ _ _
  have scalarBytes : scalarAt c.clipped.cpu (inputScalar c.clipped.cpu).base =
      scalarAt c.cpu (inputScalar c.cpu).base := by
    change scalarAt c.clipped.cpu (c.clipped.cpu.readReg64 .x0) = _
    rw [tag]
    exact viewScalar _ _ _
  refine ⟨out, scheduled, ⟨?_, ⟨?_, ?_, abi.stack, ?_, ?_⟩, abi,
    fun p held untouched => (cells p held).symm.trans (outside p untouched)⟩, owned⟩
  · have h (p q : _) (r : _) (valid : Crypto.Ed25519.PointEncode.WellFormed q) :
        PointMul.Result p q r valid → ∀ newValid, PointMul.Result p q r newValid := fun h _ => h
    exact h _ _ _ _ (by simpa only [scalarBytes, inBytes, outBytes] using claim.result) _
  · exact (congrArg State.pc sameCPU).symm.trans (claim.returns.pc.trans (tag _))
  · exact (congrArg State.status sameCPU).symm.trans claim.returns.live
  · exact (regs _).trans claim.returns.status
  · intro j
    exact (regs _).trans ((claim.returns.saved j).trans (tag _))


theorem multiplyPaired {base : Word} {c d : Invocation base} (same : SamePublic c d)
    (envC : BorrowEnvironment (PointMul.ARM64.borrow base c.cpu) (fun _ => True))
    (envD : BorrowEnvironment (PointMul.ARM64.borrow base d.cpu) (fun _ => True)) :
    ∃ outC outD events, events.length ≤ 847701 ∧
      Crypto.ARM64.Linked.LinkedSchedule (image base) envC 0 c.cpu events outC ∧
      Crypto.ARM64.Linked.LinkedSchedule (image base) envD 0 d.cpu events outD ∧
      ActualResult c outC ∧ ActualResult d outD ∧
      (∀ ev ∈ events, CallAccess (PointMul.ARM64.borrow base c.cpu) (observedAccessEvent ev)) ∧
      ∀ ev ∈ events, CallAccess (PointMul.ARM64.borrow base d.cpu) (observedAccessEvent ev) := by
  obtain ⟨_, e, left, count, claimC, startC, _, roundsC, initialC, traceC, shapeC⟩ :=
    PointMul.ARM64.serialResult c.clipped
  obtain ⟨_, f, right, _, claimD, startD, _, roundsD, initialD, traceD, shapeD⟩ :=
    PointMul.ARM64.serialResult d.clipped
  have sp : c.clipped.cpu.sp = d.clipped.cpu.sp := by
    rw [show c.clipped.cpu.sp = c.cpu.sp from view_sp _ _,
      show d.clipped.cpu.sp = d.cpu.sp from view_sp _ _, same.stack]
  have reg (r : Reg) (h : c.cpu.readReg64 r = d.cpu.readReg64 r) :
      c.clipped.cpu.readReg64 r = d.clipped.cpu.readReg64 r :=
    (view_reg _ _ r).trans (h.trans (view_reg _ _ r).symm)
  have rounds := loopTraceEqual traceC traceD
    (by rw [initialC.stack, initialD.stack, sp])
    (by rw [initialC.scalar, initialD.scalar, reg .x0 same.scalar])
  have identical : e = f := by
    rw [shapeC, shapeD, rounds, c.clipped.entry, d.clipped.entry, sp, inputPoint, inputPoint,
      reg .x1 same.point, reg .x2 same.result, reg .lr same.link]
  obtain ⟨outC, scheduleC, resultC, ownC⟩ := mulResultFromTrace c envC left claimC
  obtain ⟨outD, scheduleD, resultD, ownD⟩ := mulResultFromTrace d envD right claimD
  exact ⟨outC, outD, e, count, scheduleC, identical ▸ scheduleD, resultC, resultD, ownC, identical ▸ ownD⟩

end Crypto.Ed25519.PublicKey.ARM64.Qualified
