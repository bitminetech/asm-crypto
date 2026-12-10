import Proofs.BlsG1Neg.ARM64ActualRun
import Proofs.BlsG1Neg.ARM64Trace

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.ARM64.Imported
open Crypto.BlsG1Neg.ARM64 (Word WordGrants copyCoordinate pairCode pairEventsSeries series_events coordinate_events nextEvents)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events restore_code_events frameEnterEvents frameReturnEvents enteredState)
open Crypto.Poly1305.ARM64 (run_append callerEnter callerLeave reserveLocals releaseLocals enter_caller)

set_option maxRecDepth 16384 in
private theorem entry_events {base : Word} (c : Invocation base) :
    decodedEvents entry c.cpu = frameEnterEvents base c.cpu.sp 96#64 ++
      [⟨base + 28#64, base + 32#64, c.cpu.sp - 96#64, c.cpu.sp - 144#64, []⟩] ++
      nextEvents (base + 32#64) (c.cpu.sp - 144#64) := by
  have writes := c.prefixGrants.frameWrite
  change decodedEvents (callerEnter 48 ++ _) c.cpu = _
  rw [decodedEvents_append, enter_caller _ _ c.stackAligned c.frameAligned writes, callerEnter, decodedEvents_append,
    save_code_events _ _ c.stackAligned c.frameAligned writes,
    Crypto.HMACSHA256.ARM64.enter_code _ _ c.stackAligned c.frameAligned writes]
  simp (config := {decide := true}) [decodedEvents, enteredState, nextEvents, instructionObservation, dataAccesses,
    Crypto.Poly1305.ARM64.subImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalShift,
    Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.State.setMem, BitVec.add_assoc, c.pc, addWithCarry64_sub, BitVec.sub_sub, reserveLocals]
  change (Arm64.AddWithCarry64 (c.cpu.sp - 96#64) (~~~48#64) true).1 = _
  rw [addWithCarry64_sub, BitVec.sub_sub]
  rfl

private theorem stage_events (s : Arm64.State)
    (grant : WordGrants s.mem (s.readReg64 .x19 + 48#64) s.sp 6) :
    decodedEvents stage s = nextEvents s.pc s.sp ++ pairEventsSeries 3 (s.pc + 8#64) s.sp
      (s.readReg64 .x19 + 48#64) s.sp := by
  let positioned := position s
  have src : positioned.readReg64 .x11 = s.readReg64 .x19 + 48#64 := by
    simp (config := {decide := true}) [positioned, position, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
  have dst : positioned.readReg64 .x12 = s.sp := by
    simp (config := {decide := true}) [positioned, position, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
  have events : decodedEvents [.addSubImm .W64 .ADD .x11 .x19 48 false,
      .addSubImm .W64 .ADD .x12 .sp 0 false] s = nextEvents s.pc s.sp := by
    simp [decodedEvents, nextEvents, instructionObservation, dataAccesses, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.advancePC, Arm64.State.writeReg64, BitVec.add_assoc]
  rw [show stage = [.addSubImm .W64 .ADD .x11 .x19 48 false,
      .addSubImm .W64 .ADD .x12 .sp 0 false] ++ pairCode 3 from rfl,
    decodedEvents_append, events, position_effect]
  change nextEvents _ _ ++ decodedEvents (pairCode 3) positioned = _
  rw [series_events 3 positioned (by rwa [src, dst]), src, dst]
  rfl


private theorem args_events (s : Arm64.State) : decodedEvents args s = nextEvents s.pc s.sp := by
  simp [args, nextEvents, decodedEvents, instructionObservation, dataAccesses, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.writeReg64, BitVec.add_assoc]

def wrapperTrace (base sp src dst : Word) : List InstructionObservation :=
  frameEnterEvents base sp 96#64 ++
    [⟨base + 28#64, base + 32#64, sp - 96#64, sp - 144#64, []⟩] ++ nextEvents (base + 32#64) (sp - 144#64) ++
    (nextEvents (base + 40#64) (sp - 144#64) ++ pairEventsSeries 3 (base + 48#64) (sp - 144#64) src dst) ++
    (nextEvents (base + 72#64) (sp - 144#64) ++ pairEventsSeries 3 (base + 80#64) (sp - 144#64) (src + 96#64) (dst + 96#64)) ++
    (nextEvents (base + 104#64) (sp - 144#64) ++ pairEventsSeries 3 (base + 112#64) (sp - 144#64) (src + 48#64) (sp - 144#64)) ++
    nextEvents (base + 136#64) (sp - 144#64)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem prefix_events {base : Word} (c : Invocation base) :
    decodedEvents beforeCall c.cpu = wrapperTrace base c.cpu.sp (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x1) := by
  let g := c.prefixGrants
  have cap := capture_effect c.cpu g.aligned g.frameAligned g.frameWrite
  have x := Crypto.BlsG1Neg.ARM64.copy_coordinate (captured c.cpu) 0 (by simpa [cap.src] using g.inputX)
    (by simpa [cap.dst] using g.outputX) (by simpa [cap.src, cap.dst] using g.disjointX)
    (by simpa [cap.src, cap.dst] using g.grantX)
  have xsp : (firstCopy c.cpu).sp = c.cpu.sp - 144#64 := x.2.1.trans cap.stack
  have xsrc : (firstCopy c.cpu).readReg64 .x19 = c.cpu.readReg64 .x0 := x.2.2.2.2.1.trans cap.src
  have xdst : (firstCopy c.cpu).readReg64 .x20 = c.cpu.readReg64 .x1 := x.2.2.2.2.2.trans cap.dst
  have xpc : (firstCopy c.cpu).pc = base + 72#64 := by change (runDecoded (copyCoordinate 0) (captured c.cpu)).pc = _; rw [x.2.2.2.1, cap.pc, c.pc]; simp [BitVec.add_assoc]
  have z := Crypto.BlsG1Neg.ARM64.copy_coordinate (firstCopy c.cpu) 96 (by simpa [xsrc] using g.inputZ)
    (by simpa [xdst] using g.outputZ) (by simpa [xsrc, xdst] using g.disjointZ)
    (by simpa [xsrc, xdst] using g.grantZ)
  have zsp : (secondCopy c.cpu).sp = c.cpu.sp - 144#64 := z.2.1.trans xsp
  have zsrc : (secondCopy c.cpu).readReg64 .x19 = c.cpu.readReg64 .x0 := z.2.2.2.2.1.trans xsrc
  have zpc : (secondCopy c.cpu).pc = base + 104#64 := by change (runDecoded (copyCoordinate 96) (firstCopy c.cpu)).pc = _; rw [z.2.2.2.1, xpc]; simp [BitVec.add_assoc]
  have st := stage_copy (secondCopy c.cpu) (by simpa [zsrc] using g.inputY)
    (by simpa [zsp] using g.stackY) (by simpa [zsrc, zsp] using g.disjointY)
    (by simpa [zsrc, zsp] using g.grantY)
  have stsp : (staged c.cpu).sp = c.cpu.sp - 144#64 := st.2.1.trans zsp
  have stpc : (staged c.cpu).pc = base + 136#64 := by change (runDecoded stage (secondCopy c.cpu)).pc = _; rw [st.2.2.2.1, zpc]; simp [BitVec.add_assoc]
  have xe := coordinate_events (captured c.cpu) 0 (by simpa [cap.src, cap.dst] using g.grantX)
  have ze := coordinate_events (firstCopy c.cpu) 96 (by simpa [xsrc, xdst] using g.grantZ)
  have ye := stage_events (secondCopy c.cpu) (by simpa [zsrc, zsp] using g.grantY)
  unfold beforeCall
  simp only [decodedEvents_append, run_append]
  change decodedEvents entry c.cpu ++ decodedEvents (copyCoordinate 0) (captured c.cpu) ++
    decodedEvents (copyCoordinate 96) (firstCopy c.cpu) ++ decodedEvents stage (secondCopy c.cpu) ++
    decodedEvents args (staged c.cpu) = _
  rw [entry_events c, xe, ze, ye, args_events, cap.src, cap.dst, cap.stack, cap.pc, c.pc,
    xsrc, xdst, xsp, xpc, zsrc, zsp, zpc, stsp, stpc]
  simp only [wrapperTrace, BitVec.add_assoc, List.append_assoc,
    show (0 : BitVec 12).zeroExtend 64 = 0#64 by decide,
    show (96 : BitVec 12).zeroExtend 64 = 96#64 by decide, BitVec.add_zero,
    show 40#64 + 8#64 = 48#64 by decide, show 72#64 + 8#64 = 80#64 by decide,
    show 104#64 + 8#64 = 112#64 by decide]


attribute [local irreducible] afterFp
set_option maxRecDepth 16384 in
private theorem suffix_form {base : Word} (initial ready : Arm64.State) (g : ReturnGrants initial ready)
    (readyPC : ready.pc = base + 148#64) :
    decodedEvents afterCall ready =
      [⟨base + 148#64, base + 152#64, initial.sp - 144#64, initial.sp - 144#64, []⟩,
       ⟨base + 152#64, base + 156#64, initial.sp - 144#64, initial.sp - 96#64, []⟩] ++
      frameReturnEvents (base + 156#64) (initial.sp - 96#64) 96#64 (initial.readReg64 .lr) := by
  have saved := g.saved 1
  have readySP : ready.sp = initial.sp - 144#64 := g.stack
  have savedLR : ready.mem.read64 (ready.sp + 56#64) = initial.readReg64 .lr := by
    simpa (config := {decide := true}) [BitVec.add_assoc, Crypto.HMACSHA256.ARM64.savedRegister] using saved
  have aligned : (releaseLocals (Crypto.BlsG1Neg.ARM64.returnStatus ready) 48).spAligned = true := by
    change (((ready.sp + 48#64) &&& 15#64) == 0#64) = true
    exact g.aligned
  have reads : ∀ i : Fin 12, (releaseLocals (Crypto.BlsG1Neg.ARM64.returnStatus ready) 48).mem.canRead
      ((releaseLocals (Crypto.BlsG1Neg.ARM64.returnStatus ready) 48).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := g.read
  change decodedEvents ([.moveWide .W64 .MOVZ .x0 0 0] ++ callerLeave 48) ready = _
  rw [decodedEvents_append, Crypto.BlsG1Neg.ARM64.status_effect]
  change _ ++ decodedEvents ([Crypto.Poly1305.ARM64.addImm .sp .sp 48] ++ _) _ = _
  have release : runDecoded [Crypto.Poly1305.ARM64.addImm .sp .sp 48] (Crypto.BlsG1Neg.ARM64.returnStatus ready) =
      releaseLocals (Crypto.BlsG1Neg.ARM64.returnStatus ready) 48 := Crypto.Poly1305.ARM64.release_locals _ _
  rw [decodedEvents_append, release]
  change _ ++ (_ ++ decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96#64) _) = _
  rw [restore_code_events _ _ aligned reads]
  simp (config := {decide := true}) [decodedEvents, instructionObservation, dataAccesses,
    Crypto.BlsG1Neg.ARM64.returnStatus, releaseLocals, Crypto.Poly1305.ARM64.addImm,
    Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setPC, BitVec.add_assoc, addWithCarry64_add, readyPC, readySP, savedLR]
  have lrSaved := savedLR
  rw [readySP] at lrSaved
  have stackEq : initial.sp - 144#64 + 48#64 = initial.sp - 96#64 := by bv_decide
  exact ⟨stackEq, by rw [stackEq, lrSaved]⟩

theorem suffix_events {base : Word} (c : Invocation base) :
    decodedEvents afterCall (afterFp c.cpu) =
      [⟨base + 148#64, base + 152#64, c.cpu.sp - 144#64, c.cpu.sp - 144#64, []⟩,
       ⟨base + 152#64, base + 156#64, c.cpu.sp - 144#64, c.cpu.sp - 96#64, []⟩] ++
      frameReturnEvents (base + 156#64) (c.cpu.sp - 96#64) 96#64 (c.cpu.readReg64 .lr) :=
  suffix_form c.cpu (afterFp c.cpu) c.returnGrants c.childSerial.2.1

#print axioms suffix_events
#print axioms prefix_events
#print axioms entry_events
#print axioms stage_events
end Crypto.BlsG1Neg.ARM64Actual
