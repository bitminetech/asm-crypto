import Proofs.Ed25519Sign.ARM64PointMul
import Proofs.Ed25519Sign.ARM64Schedule

namespace Crypto.Ed25519.Sign.ARM64.Multiply

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Ed25519.PointMul.ARM64
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped view_sp view_reg restore_linked_path)

structure Ownership (base : Word) (cpu : State) (scope : BorrowScope) : Prop where
  protectedBytes : ∀ p, (borrow base cpu).protected p → scope.protected p
  exclusiveBytes : ∀ p, (borrow base cpu).exclusive p → scope.exclusive p

private theorem lift {base : Word} (c : Invocation base) {scope : BorrowScope}
    (owned : Ownership base c.cpu scope) (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) {serial obs}
    (run : LinkedExecution (Crypto.Ed25519.PointMul.ARM64.image base) c.clipped.cpu obs serial)
    (claim : SerialResult base c.clipped serial) :
    ∃ out, (∀ fpcr, Schedule env tick ⟨c.cpu, fpcr⟩ obs ⟨out, fpcr⟩) ∧ ActualResult c out ∧
      (∀ p, scope.protected p → ¬(borrow base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p) := by
  have smallABI := modeledABI run claim.returns
  have access := run.borrowed_accesses (view_scoped (borrow base c.cpu) c.cpu.mem)
  obtain ⟨mid, path, endpoint, outside⟩ := restore_linked_path run c.cpu rfl
  have promoted : ∀ e ∈ obs, CallAccess scope (observedAccessEvent e) := by
    intro e seen
    obtain ⟨read, write, free, protection⟩ := access e seen
    exact ⟨fun p hit => owned.protectedBytes p (read p hit),
      fun p hit => owned.exclusiveBytes p (write p hit), free, protection⟩
  obtain ⟨out, scheduled, registers, cells⟩ := path.scheduled_owned env promoted tick c.cpu rfl (fun _ _ => rfl)
  have sameCPU : CPUProjection serial = CPUProjection out := by rw [endpoint, viewProjection, registers]
  have registersAt (r : Reg) : out.readReg64 r = serial.readReg64 r := by
    rw [← projection_read64 out, ← sameCPU, projection_read64]
  have tag : ∀ r, c.clipped.cpu.readReg64 r = c.cpu.readReg64 r := view_reg _ _
  have abi : ModeledCPUABI c.cpu out := by
    refine ⟨?_, (congrArg State.sp sameCPU).symm.trans smallABI.stack,
      (congrArg State.vregs sameCPU).symm.trans smallABI.vectors, (congrArg State.fpsr sameCPU).symm.trans smallABI.fpsr,
      (congrArg State.tpidrEl0 sameCPU).symm.trans smallABI.threadPointer⟩
    funext i
    exact (registersAt _).trans ((congrFun smallABI.nonvolatile i).trans (tag _))
  have outBytes : pointAt serial (outputPoint c.clipped.cpu).base = pointAt out (outputPoint c.cpu).base := by
    change pointAt serial (c.clipped.cpu.readReg64 .x2) = _
    rw [tag, endpoint, viewPoint]
    apply keepPoint
    intro j
    exact cells _ (owned.exclusiveBytes _ (.inr (caller_region_contains_offset _ c.outputFits j.val j.isLt)) |> Or.inr)
  have inBytes : pointAt c.clipped.cpu (inputPoint c.clipped.cpu).base = pointAt c.cpu (inputPoint c.cpu).base := by
    change pointAt c.clipped.cpu (c.clipped.cpu.readReg64 .x1) = _
    rw [tag]
    exact viewPoint _ _ _
  have scalarBytes : scalarAt c.clipped.cpu (inputScalar c.clipped.cpu).base =
      scalarAt c.cpu (inputScalar c.cpu).base := by
    change scalarAt c.clipped.cpu (c.clipped.cpu.readReg64 .x0) = _
    rw [tag]
    exact viewScalar _ _ _
  have preserved : ∀ p, scope.protected p → ¬(borrow base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p := fun p h untouched => (cells p h).symm.trans (outside p untouched)
  refine ⟨out, fun fpcr => Schedule.ofLocal scheduled fpcr, ⟨?_, ⟨?_, ?_, abi.stack, ?_, ?_⟩, abi,
    fun p h => preserved p (owned.protectedBytes p h)⟩, preserved⟩
  · have h (p q : _) (r : _) (valid : Crypto.Ed25519.PointEncode.WellFormed q) :
        Crypto.Ed25519.PointMul.Result p q r valid → ∀ newValid, Crypto.Ed25519.PointMul.Result p q r newValid :=
      fun h _ => h
    exact h _ _ _ _ (by simpa only [scalarBytes, inBytes, outBytes] using claim.result) _
  · exact (congrArg State.pc sameCPU).symm.trans (claim.returns.pc.trans (tag _))
  · exact (congrArg State.status sameCPU).symm.trans claim.returns.live
  · exact (registersAt _).trans claim.returns.status
  · intro j
    exact (registersAt _).trans ((claim.returns.saved j).trans (tag _))

theorem scheduled_pair {base : Word} {c d : Invocation base} (same : SamePublic c d)
    {scopeC scopeD : BorrowScope} (ownedC : Ownership base c.cpu scopeC) (ownedD : Ownership base d.cpu scopeD)
    (envC : BorrowEnvironment scopeC (fun _ => True)) (envD : BorrowEnvironment scopeD (fun _ => True))
    (tick : Nat) :
    ∃ outC outD events,
      (∀ fpcr, Schedule envC tick ⟨c.cpu, fpcr⟩ events ⟨outC, fpcr⟩) ∧
      (∀ fpcr, Schedule envD tick ⟨d.cpu, fpcr⟩ events ⟨outD, fpcr⟩) ∧
      events.length ≤ 847701 ∧ ActualResult c outC ∧ ActualResult d outD ∧
      (∀ p, scopeC.protected p → ¬(borrow base c.cpu).exclusive p → outC.mem.cells p = c.cpu.mem.cells p) ∧
      (∀ p, scopeD.protected p → ¬(borrow base d.cpu).exclusive p → outD.mem.cells p = d.cpu.mem.cells p) := by
  obtain ⟨_, e, left, count, valueC, startC, _, roundsC, initialC, traceC, shapeC⟩ := serialResult c.clipped
  obtain ⟨_, f, right, _, valueD, startD, _, roundsD, initialD, traceD, shapeD⟩ := serialResult d.clipped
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
  obtain ⟨outC, scheduleC, resultC, frameC⟩ := lift c ownedC envC tick left valueC
  obtain ⟨outD, scheduleD, resultD, frameD⟩ := lift d ownedD envD tick right valueD
  exact ⟨outC, outD, e, scheduleC, identical ▸ scheduleD, count, resultC, resultD, frameC, frameD⟩

structure Footprint (scope : BorrowScope) (base root : Word) : Prop where
  frame : ∀ p, (localFrame root).Contains p → scope.exclusive p
  point : ∀ p, (basePointRegion base).Contains p → scope.protected p
  image : LinkedFootprint scope (base + 2272#64)

structure Input (slot : Slot) (base root : Word) (scope : BorrowScope) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage)
  live : s.status = .Running
  sp : s.sp = root - 576#64
  code : (program base).CodeLoaded s.mem
  codeOwned : ∀ i < 300, scope.protected (base + BitVec.ofNat 64 i)
  align : base.toNat % 4 = 0
  stack : HashStack root s.mem
  images : ChildImages (base + 2272#64) root s.mem
  point : BasePoint base root s.mem
  footprint : Footprint scope base root

private theorem alignedAddress {base : Word} (slot : Slot) (align : base.toNat % 4 = 0) :
    (base + BitVec.ofNat 64 (stageSite slot.stage + 4)).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, align]
  cases slot <;> decide

private def argument {slot base root scope s} (caller : Input slot base root scope s)
    (entry : State) (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (cells : SameCellsOn scope.protected s.mem entry.mem) : Invocation (base + 2272#64) := by
  refine admit slot base root s entry caller.pc caller.sp caller.live projection
    (caller.stack.transfer (fun p hit => (cells p (.inr (caller.footprint.frame _ hit))).symm))
    (caller.images.transfer caller.footprint.image cells)
    (caller.point.transfer (fun p hit => (cells p (caller.footprint.point _ hit)).symm)) ?_
  rw [returnAddress slot base s entry caller.pc projection]
  exact alignedAddress slot caller.align

private theorem argumentScope {slot base root scope s} (caller : Input slot base root scope s)
    (entry : State) (view : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (cells : SameCellsOn scope.protected s.mem entry.mem) :
    Ownership (base + 2272#64) (argument caller entry view cells).cpu scope := by
  have geometry := regions slot base root s entry caller.pc caller.sp view
  have valid := Crypto.HMACSHA256.stackRegion_valid root 1792 caller.stack.space
  have ownership : ∀ p, (borrow (base + 2272#64) entry).exclusive p → scope.exclusive p := by
    intro p hit
    apply caller.footprint.frame
    rcases hit with stack | output
    · exact Crypto.HMACSHA256.regionSlice_inside _ _ _ valid (by decide : 0 + 1216 ≤ 1792) p
        (geometry.1 ▸ stack)
    · exact Crypto.HMACSHA256.regionSlice_inside _ _ _ valid (by decide : 1216 + 352 + 128 ≤ 1792) p
        (geometry.2.2.2.2 ▸ output)
  refine ⟨?_, ownership⟩
  intro p hit
  change (borrow (base + 2272#64) entry).protected p at hit
  rcases hit with (wrapper | double | add | coefficient | scalar | point) | own
  · exact caller.footprint.image.root p wrapper
  · exact caller.footprint.image.double p double
  · exact caller.footprint.image.add p add
  · exact caller.footprint.image.coefficient p coefficient
  · apply Or.inr (caller.footprint.frame p _)
    exact Crypto.HMACSHA256.regionSlice_inside _ _ _ valid
      (by change 1216 + slot.scalar + 32 ≤ 1792; cases slot <;> decide) p (geometry.2.2.2.1 ▸ scalar)
  · exact caller.footprint.point p (geometry.2.2.1 ▸ point)
  · exact .inr (ownership p own)

set_option maxHeartbeats 2400000 in
theorem stage_pair {slot base root scopeL scopeR s t}
    (left : Input slot base root scopeL s) (right : Input slot base root scopeR t)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events, ∃ a b : Invocation (base + 2272#64),
      (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ 847705 ∧
      a.cpu.readReg64 .x0 = s.sp + BitVec.ofNat 64 slot.scalar ∧
      b.cpu.readReg64 .x0 = t.sp + BitVec.ofNat 64 slot.scalar ∧
      a.cpu.readReg64 .x2 = s.sp + 352#64 ∧ b.cpu.readReg64 .x2 = t.sp + 352#64 ∧
      outL.pc = base + BitVec.ofNat 64 (stageSite slot.stage + 4) ∧
      outR.pc = base + BitVec.ofNat 64 (stageSite slot.stage + 4) ∧
      ActualResult a outL ∧ ActualResult b outR ∧
      (∀ p, scopeL.protected p → ¬(borrow (base + 2272#64) a.cpu).exclusive p →
        outL.mem.cells p = s.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(borrow (base + 2272#64) b.cpu).exclusive p →
        outR.mem.cells p = t.mem.cells p) := by
  obtain ⟨entryL, setupL, runL, steps, viewL, heldL, _, traceL⟩ :=
    dispatch_scheduled slot.stage left.pc left.live left.code left.codeOwned envL tick
  obtain ⟨entryR, setupR, runR, _, viewR, heldR, _, traceR⟩ :=
    dispatch_scheduled slot.stage right.pc right.live right.code right.codeOwned envR tick
  have same : setupL = setupR := by rw [traceL, traceR, left.sp, right.sp]
  let a := argument left entryL viewL heldL
  let b := argument right entryR viewR heldR
  obtain ⟨_, spL, _, scalarL, pointL, outputL⟩ := setup slot base s entryL left.pc viewL
  obtain ⟨_, spR, _, scalarR, pointR, outputR⟩ := setup slot base t entryR right.pc viewR
  have sp := left.sp.trans right.sp.symm
  have returnL := returnAddress slot base s entryL left.pc viewL
  have returnR := returnAddress slot base t entryR right.pc viewR
  have pub : SamePublic a b := by
    refine ⟨spL.trans (sp.trans spR.symm), ?_, pointL.trans pointR.symm, ?_, returnL.trans returnR.symm⟩
    · change entryL.readReg64 .x0 = entryR.readReg64 .x0
      rw [scalarL, scalarR, sp]
    · change entryL.readReg64 .x2 = entryR.readReg64 .x2
      rw [outputL, outputR, sp]
  obtain ⟨outL, outR, childEvents, childL, childR, work, valueL, valueR, frameL, frameR⟩ :=
    scheduled_pair pub (argumentScope left entryL viewL heldL) (argumentScope right entryR viewR heldR)
      envL envR (tick + setupL.length)
  refine ⟨outL, outR, setupL ++ childEvents, a, b, ?_, ?_, ?_, scalarL, scalarR, outputL, outputR,
    valueL.returns.pc.trans returnL, valueR.returns.pc.trans returnR, valueL, valueR, ?_, ?_⟩
  · intro fpcr
    exact (Schedule.ofLocal runL fpcr).append (childL fpcr)
  · intro fpcr
    rw [same]
    exact (Schedule.ofLocal runR fpcr).append (by simpa only [← same] using childR fpcr)
  · rw [List.length_append, steps]
    cases slot <;> change 4 + childEvents.length ≤ 847705 <;> omega
  · exact fun p owned outside => (frameL p owned outside).trans (heldL p owned).symm
  · exact fun p owned outside => (frameR p owned outside).trans (heldR p owned).symm

#print axioms scheduled_pair
#print axioms stage_pair

end Crypto.Ed25519.Sign.ARM64.Multiply
