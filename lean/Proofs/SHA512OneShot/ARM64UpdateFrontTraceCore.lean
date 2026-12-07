import Proofs.SHA512OneShot.ARM64UpdateControl
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (updateFrontCode updateFrontCodeAt)

private def updateFrontEvents (delta pc sp ctx desc : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, desc + 8#64, 8⟩]⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨false, desc + 16#64, 8⟩]⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
    ⟨pc + 16#64, pc + 20#64, sp, sp, [⟨false, ctx + 64#64, 8⟩]⟩,
    ⟨pc + 20#64, pc + 24#64, sp, sp, []⟩,
    ⟨pc + 24#64, pc + 28#64, sp, sp, []⟩,
    ⟨pc + 28#64, pc + 32#64, sp, sp, [⟨true, ctx + 64#64, 8⟩]⟩,
    ⟨pc + 32#64, pc + (32#64 + delta), sp, sp, []⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem updateFront_observed_at (s : Arm64.State) (length delta : Word) (ready : UpdateFrontGrants s length) :
    decodedEvents (updateFrontCodeAt delta) s = updateFrontEvents delta s.pc s.sp (s.readReg64 .x0) (s.readReg64 .x1) := by
  obtain ⟨off, len, count, write, amount, empty⟩ := ready
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte]
    at off len count write amount empty
  have mask : Arm64.evalLogical .W64 .AND 0#64 127#64 Arm64.PState.zero = (0#64, none) := rfl
  simp (config := {decide := true}) [decodedEvents, updateFrontEvents, instructionObservation, dataAccesses,
    updateFrontCodeAt, updateFrontCode, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.execLogicalImm,
    Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.execLdr, Arm64.execStr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    addWithCarry64_add, off, len, count, write, amount, empty, mask, BitVec.add_assoc]

theorem updateFront_tracePublic_at (delta : Word) {s t : Arm64.State} {bytesS bytesT : Word} (a : UpdateFrontGrants s bytesS) (b : UpdateFrontGrants t bytesT)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (ctx : s.readReg64 .x0 = t.readReg64 .x0) (descriptor : s.readReg64 .x1 = t.readReg64 .x1) :
    decodedEvents (updateFrontCodeAt delta) s = decodedEvents (updateFrontCodeAt delta) t := by
  rw [updateFront_observed_at s bytesS delta a, updateFront_observed_at t bytesT delta b, pc, sp, ctx, descriptor]


end Crypto.SHA512OneShot.ARM64
