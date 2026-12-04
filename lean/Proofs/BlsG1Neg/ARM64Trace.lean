import Proofs.BlsG1Neg.ARM64Path
import Proofs.BlsG1Neg.ARM64CopyTrace
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsG1Neg.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events restore_code_events
  frameEnterEvents frameReturnEvents enter_code frameMem restoreCode)
open Crypto.Poly1305.ARM64 (Replay run_append)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)

theorem replay_observes {image : Arm64.Program} {code : List Arm64.Instr} {s out : Arm64.State}
    {seen : List InstructionObservation} (run : Replay image s code seen out) : seen = decodedEvents code s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih =>
    rw [decodedEvents, ih]
    rfl

def nextEvents (pc sp : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩]

private theorem arguments_events (s : Arm64.State) : decodedEvents arguments s = nextEvents s.pc s.sp := by
  simp [arguments, nextEvents, decodedEvents, instructionObservation, dataAccesses, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.writeReg64, BitVec.add_assoc]

private theorem entry_events {base : Word} (c : Invocation base) :
    decodedEvents entry c.cpu = frameEnterEvents base c.cpu.sp 96#64 ++
      nextEvents (base + 28#64) (frameRegion c.cpu).base := by
  rw [entry, decodedEvents_append, save_code_events _ _ c.stackAligned c.frameAligned c.frame_writes,
    enter_code _ _ c.stackAligned c.frameAligned c.frame_writes, c.pc]
  simp [nextEvents, frameRegion, decodedEvents, instructionObservation, dataAccesses,
    Crypto.HMACSHA256.ARM64.enteredState, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc]
  exact c.pc

private theorem position_events (s : Arm64.State) (offset : BitVec 12) :
    decodedEvents [.addSubImm .W64 .ADD .x11 .x19 offset false,
      .addSubImm .W64 .ADD .x12 .x20 offset false] s = nextEvents s.pc s.sp := by
  simp [decodedEvents, nextEvents, instructionObservation, dataAccesses, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.writeReg64, BitVec.add_assoc]

private theorem coordinate_events (s : Arm64.State) (offset : BitVec 12)
    (grant : WordGrants s.mem (s.readReg64 .x19 + offset.zeroExtend 64)
      (s.readReg64 .x20 + offset.zeroExtend 64) 6) :
    decodedEvents (copyCoordinate offset) s =
      nextEvents s.pc s.sp ++ pairEventsSeries 3 (s.pc + 8#64) s.sp
        (s.readReg64 .x19 + offset.zeroExtend 64) (s.readReg64 .x20 + offset.zeroExtend 64) := by
  let stage := position s offset
  have source : stage.readReg64 .x11 = s.readReg64 .x19 + offset.zeroExtend 64 := by
    simp (config := {decide := true}) [stage, position, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
  have target : stage.readReg64 .x12 = s.readReg64 .x20 + offset.zeroExtend 64 := by
    simp (config := {decide := true}) [stage, position, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
  rw [copy_partition, decodedEvents_append, position_events, position_effect]
  change nextEvents _ _ ++ decodedEvents (pairCode 3) stage = _
  rw [series_events 3 stage (by rwa [source, target]), source, target]
  rfl

def wrapperTrace (base sp src dst : Word) : List InstructionObservation :=
  frameEnterEvents base sp 96#64 ++ nextEvents (base + 28#64) (sp - 96#64) ++
    (nextEvents (base + 36#64) (sp - 96#64) ++ pairEventsSeries 3 (base + 44#64) (sp - 96#64) src dst) ++
    (nextEvents (base + 68#64) (sp - 96#64) ++ pairEventsSeries 3 (base + 76#64) (sp - 96#64) (src + 96#64) (dst + 96#64)) ++
    nextEvents (base + 100#64) (sp - 96#64)

private theorem sequence_events (s initial : Arm64.State) (entryEq : runDecoded entry s = initial) :
    decodedEvents beforeCall s =
      decodedEvents entry s ++ decodedEvents (copyCoordinate 0) initial ++
        decodedEvents (copyCoordinate 96) (runDecoded (copyCoordinate 0) initial) ++
        decodedEvents arguments (runDecoded (copyCoordinate 96) (runDecoded (copyCoordinate 0) initial)) := by
  unfold beforeCall
  simp only [decodedEvents_append, run_append, entryEq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
private theorem trace_x {base : Word} (c : Invocation base) :
    decodedEvents (copyCoordinate 0) (entered c.cpu) =
      nextEvents (base + 36#64) (frameRegion c.cpu).base ++
        pairEventsSeries 3 (base + 44#64) (frameRegion c.cpu).base
          (inputAddress c.cpu) (outputAddress c.cpu) := by
  let s := c.cpu
  let initial := entered s
  obtain ⟨initialSrc, initialDst, initialMem, initialSp, _, initialPc⟩ := entered_effect s
  have source0 : initial.readReg64 .x19 + (0 : BitVec 12).zeroExtend 64 = coordinate (inputAddress s) 0 := by
    rw [show initial.readReg64 .x19 = s.readReg64 .x0 from initialSrc]
    rfl
  have dest0 : initial.readReg64 .x20 + (0 : BitVec 12).zeroExtend 64 = coordinate (outputAddress s) 0 := by
    rw [show initial.readReg64 .x20 = s.readReg64 .x1 from initialDst]
    rfl
  have grants0 : WordGrants initial.mem (coordinate (inputAddress s) 0) (coordinate (outputAddress s) 0) 6 := by
    rw [show initial.mem = frameMem s 96#64 from initialMem, frameMem]
    exact grants_written _ _ _ (c.coordinateGrants 0) _
  have position0 : initial.pc = base + 36#64 := by
    change (entered s).pc = _
    rw [initialPc, c.pc]
  have xEvents := coordinate_events initial 0 (by rwa [source0, dest0])
  rw [source0, dest0, position0, initialSp, BitVec.add_assoc] at xEvents
  have xCoordinate (a : Word) : coordinate a 0 = a := by
    change a + 0#64 = a
    exact BitVec.add_zero a
  simpa only [xCoordinate, frameRegion, show 36#64 + 8#64 = 44#64 by decide +kernel] using xEvents

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
private theorem trace_z {base : Word} (c : Invocation base) (p : Prepared c) :
    decodedEvents (copyCoordinate 96) (firstCopy c.cpu) =
      nextEvents (base + 68#64) (frameRegion c.cpu).base ++
        pairEventsSeries 3 (base + 76#64) (frameRegion c.cpu).base
          (inputAddress c.cpu + 96#64) (outputAddress c.cpu + 96#64) := by
  let s := c.cpu
  have source2 : (firstCopy s).readReg64 .x19 + (96 : BitVec 12).zeroExtend 64 = coordinate (inputAddress s) 2 :=
    congrArg (· + (96 : BitVec 12).zeroExtend 64) p.firstSrc
  have dest2 : (firstCopy s).readReg64 .x20 + (96 : BitVec 12).zeroExtend 64 = coordinate (outputAddress s) 2 :=
    congrArg (· + (96 : BitVec 12).zeroExtend 64) p.firstDst
  have grants2 : WordGrants (firstCopy s).mem (coordinate (inputAddress s) 2) (coordinate (outputAddress s) 2) 6 := by
    rw [p.firstMemory, copyCoordinateWords, frameMem]
    exact grants_written _ _ _ (grants_written _ _ _ (c.coordinateGrants 2) _) _
  have zEvents := coordinate_events (firstCopy s) 96 (by rwa [source2, dest2])
  rw [source2, dest2, p.firstPc, p.firstSp, BitVec.add_assoc] at zEvents
  exact zEvents

set_option maxRecDepth 8192 in
theorem prefix_events {base : Word} (c : Invocation base) (p : Prepared c) :
    decodedEvents beforeCall c.cpu = wrapperTrace base c.cpu.sp (inputAddress c.cpu) (outputAddress c.cpu) := by
  have atEntry := enter_effect c.cpu c.stackAligned c.frameAligned c.frame_writes
  rw [sequence_events _ _ atEntry]
  change decodedEvents entry c.cpu ++ decodedEvents (copyCoordinate 0) (entered c.cpu) ++
    decodedEvents (copyCoordinate 96) (firstCopy c.cpu) ++ decodedEvents arguments (secondCopy c.cpu) = _
  rw [entry_events c, trace_x c, trace_z c p, arguments_events, p.secondPc, p.secondSp]
  simp only [wrapperTrace, frameRegion, List.append_assoc]

private theorem return_status_sp (s : Arm64.State) : (returnStatus s).sp = s.sp := rfl

private theorem suffix_form (s : Arm64.State) (aligned : (returnStatus s).spAligned = true)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents afterCall s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩] ++
        frameReturnEvents (s.pc + 4#64) s.sp 96#64 (s.mem.read64 (s.sp + 8#64)) := by
  have read' : ∀ i : Fin 12, (returnStatus s).mem.canRead
      ((returnStatus s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := read
  rw [afterCall, decodedEvents_append, status_effect, restore_code_events _ _ aligned read']
  rfl

set_option maxRecDepth 8192 in
theorem suffix_events {base : Word} (c : Invocation base) (p : Prepared c) (f : FpReturned c) :
    decodedEvents afterCall (afterFp c.cpu) =
      [⟨base + 112#64, base + 116#64, (frameRegion c.cpu).base, (frameRegion c.cpu).base, []⟩] ++
      frameReturnEvents (base + 116#64) (frameRegion c.cpu).base 96#64 (c.cpu.readReg64 .lr) := by
  let ready := afterFp c.cpu
  have live : (returnStatus ready).spAligned = true := by
    unfold Arm64.State.spAligned
    rw [return_status_sp, f.sp]
    change (c.cpu.sp - 96#64 &&& 15#64 == 0#64) = true
    simp [c.frameAligned]
  have saved := frame_saved p f 1
  change ready.mem.read64 (ready.sp + 8#64) = _ at saved
  rw [suffix_form _ live (frame_readable p f), saved, f.pc, f.sp]
  rw [BitVec.add_assoc]
  rfl

end Crypto.BlsG1Neg.ARM64
