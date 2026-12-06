import Proofs.Ed25519PublicKey.ARM64PowerLoopTrace
import Proofs.Ed25519PublicKey.ARM64CallerReturnTrace
import Proofs.Ed25519PublicKey.ARM64PowerSeed

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay enter_caller leave_caller)
open Crypto.Reference.SHA512Block (Word)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

private def powerSetupEvents (pc sp source : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨false, source, 8⟩, ⟨false, source + 8#64, 8⟩]⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, [⟨false, source + 16#64, 8⟩, ⟨false, source + 24#64, 8⟩]⟩,
    ⟨pc + 16#64, pc + 20#64, sp, sp, [⟨true, sp, 8⟩, ⟨true, sp + 8#64, 8⟩]⟩,
    ⟨pc + 20#64, pc + 24#64, sp, sp, [⟨true, sp + 16#64, 8⟩, ⟨true, sp + 24#64, 8⟩]⟩,
    ⟨pc + 24#64, pc + 28#64, sp, sp, []⟩,
    ⟨pc + 28#64, pc + 32#64, sp, sp, [⟨true, sp + 32#64, 8⟩, ⟨true, sp + 40#64, 8⟩]⟩,
    ⟨pc + 32#64, pc + 36#64, sp, sp, [⟨true, sp + 48#64, 8⟩, ⟨true, sp + 56#64, 8⟩]⟩,
    ⟨pc + 36#64, pc + 40#64, sp, sp, []⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
private theorem powerSetup_observes (s : Arm64.State) (a : PowerSeedAccess s) :
    decodedEvents powerSetup s = powerSetupEvents s.pc s.sp (s.readReg64 .x0) := by
  have aligned := a.aligned
  unfold Arm64.State.spAligned at aligned
  have r0 := a.read 0
  have r1 := a.read 1
  have r2 := a.read 2
  have r3 := a.read 3
  have w0 := a.write 0
  have w1 := a.write 1
  have w2 := a.write 2
  have w3 := a.write 3
  have w4 := a.write 4
  have w5 := a.write 5
  have w6 := a.write 6
  have w7 := a.write 7
  simp (config := {decide := true}) [powerSeedSource, Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc]
    at r0 r1 r2 r3 w0 w1 w2 w3 w4 w5 w6 w7
  change decodedEvents [.logicalShift .W64 .ORR .x19 .xzr .x2 .LSL 0,
    .logicalShift .W64 .ORR .x21 .xzr .x1 .LSL 0,
    .ldp .W64 false .x9 .x10 (.Offset .x0 0), .ldp .W64 false .x11 .x12 (.Offset .x0 16#64),
    .stp .W64 .x9 .x10 (.Offset .sp 0), .stp .W64 .x11 .x12 (.Offset .sp 16#64),
    .moveWide .W64 .MOVZ .x9 1#16 0, .stp .W64 .x9 .xzr (.Offset .sp 32#64),
    .stp .W64 .xzr .xzr (.Offset .sp 48#64), .moveWide .W64 .MOVZ .x20 254#16 0] s = _
  simp (config := {decide := true}) [powerSetupEvents, decodedEvents, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.execMoveWide, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode, Arm64.State.spAligned,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.readReg, Arm64.State.setMem, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    aligned, r0, r1, r2, r3, w0, w1, w2, w3, w4, w5, w6, w7, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem powerSetup_control (s : Arm64.State) (a : PowerSeedAccess s) :
    let out := runDecoded powerSetup s
    out.status = s.status ∧ out.readReg64 .x20 = 254#64 ∧ out.readReg64 .x21 = s.readReg64 .x1 := by
  have aligned := a.aligned
  unfold Arm64.State.spAligned at aligned
  have r0 := a.read 0
  have r1 := a.read 1
  have r2 := a.read 2
  have r3 := a.read 3
  have w0 := a.write 0
  have w1 := a.write 1
  have w2 := a.write 2
  have w3 := a.write 3
  have w4 := a.write 4
  have w5 := a.write 5
  have w6 := a.write 6
  have w7 := a.write 7
  simp (config := {decide := true}) [powerSeedSource, Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc]
    at r0 r1 r2 r3 w0 w1 w2 w3 w4 w5 w6 w7
  change let out := runDecoded [.logicalShift .W64 .ORR .x19 .xzr .x2 .LSL 0,
    .logicalShift .W64 .ORR .x21 .xzr .x1 .LSL 0,
    .ldp .W64 false .x9 .x10 (.Offset .x0 0), .ldp .W64 false .x11 .x12 (.Offset .x0 16#64),
    .stp .W64 .x9 .x10 (.Offset .sp 0), .stp .W64 .x11 .x12 (.Offset .sp 16#64),
    .moveWide .W64 .MOVZ .x9 1#16 0, .stp .W64 .x9 .xzr (.Offset .sp 32#64),
    .stp .W64 .xzr .xzr (.Offset .sp 48#64), .moveWide .W64 .MOVZ .x20 254#16 0] s
    out.status = s.status ∧ out.readReg64 .x20 = 254#64 ∧ out.readReg64 .x21 = s.readReg64 .x1
  simp (config := {decide := true}) [runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.execMoveWide, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode, Arm64.State.spAligned,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.readReg, Arm64.State.setMem, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    aligned, r0, r1, r2, r3, w0, w1, w2, w3, w4, w5, w6, w7, BitVec.add_assoc]

theorem powerSetup_nextPC (s : Arm64.State) (a : PowerSeedAccess s) : (runDecoded powerSetup s).pc = s.pc + 40#64 := by
  have observations := powerSetup_observes s a
  have event : (decodedEvents powerSetup s)[9]?.map InstructionObservation.nextPC = some (s.pc + 40#64) := by
    rw [observations]
    rfl
  change some (runDecoded powerSetup s).pc = some (s.pc + 40#64) at event
  exact Option.some.inj event

theorem powerSetup_tracePublic {s t : Arm64.State} (a : PowerSeedAccess s) (b : PowerSeedAccess t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (src : s.readReg64 .x0 = t.readReg64 .x0) :
    decodedEvents powerSetup s = decodedEvents powerSetup t := by
  rw [powerSetup_observes s a, powerSetup_observes t b, pc, sp, src]

private def powerCopyEvents (pc sp dst : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, sp + 32#64, 8⟩, ⟨false, sp + 40#64, 8⟩]⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, sp + 48#64, 8⟩, ⟨false, sp + 56#64, 8⟩]⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨true, dst, 8⟩, ⟨true, dst + 8#64, 8⟩]⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, [⟨true, dst + 16#64, 8⟩, ⟨true, dst + 24#64, 8⟩]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem powerCopy_observes (s : Arm64.State) (a : PowerCopyAccess s) :
    decodedEvents powerOutput s = powerCopyEvents s.pc s.sp (s.readReg64 .x19) := by
  have aligned := a.aligned
  unfold Arm64.State.spAligned at aligned
  have r0 := a.read 0
  have r1 := a.read 1
  have r2 := a.read 2
  have r3 := a.read 3
  have w0 := a.write 0
  have w1 := a.write 1
  have w2 := a.write 2
  have w3 := a.write 3
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc]
    at r0 r1 r2 r3 w0 w1 w2 w3
  simp (config := {decide := true}) [powerOutput, powerCopyEvents, decodedEvents, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.evalAddrMode, Arm64.State.spAligned,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.readReg, Arm64.State.setMem, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    aligned, r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem powerCopy_status (s : Arm64.State) (a : PowerCopyAccess s) :
    (runDecoded powerOutput s).status = s.status := by
  have aligned := a.aligned
  unfold Arm64.State.spAligned at aligned
  have r0 := a.read 0
  have r1 := a.read 1
  have r2 := a.read 2
  have r3 := a.read 3
  have w0 := a.write 0
  have w1 := a.write 1
  have w2 := a.write 2
  have w3 := a.write 3
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc]
    at r0 r1 r2 r3 w0 w1 w2 w3
  simp (config := {decide := true}) [powerOutput, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.evalAddrMode, Arm64.State.spAligned,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.readReg, Arm64.State.setMem, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    aligned, r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc]

theorem powerCopy_nextPC (s : Arm64.State) (a : PowerCopyAccess s) :
    (runDecoded powerOutput s).pc = s.pc + 16#64 := by
  have observed := powerCopy_observes s a
  have event : (decodedEvents powerOutput s)[3]?.map InstructionObservation.nextPC = some (s.pc + 16#64) := by
    rw [observed]
    rfl
  change some (runDecoded powerOutput s).pc = some (s.pc + 16#64) at event
  exact Option.some.inj event

theorem powerCopy_tracePublic {s t : Arm64.State} (a : PowerCopyAccess s) (b : PowerCopyAccess t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dst : s.readReg64 .x19 = t.readReg64 .x19) :
    decodedEvents powerOutput s = decodedEvents powerOutput t := by
  rw [powerCopy_observes s a, powerCopy_observes t b, pc, sp, dst]

end Crypto.Ed25519.PublicKey.ARM64
