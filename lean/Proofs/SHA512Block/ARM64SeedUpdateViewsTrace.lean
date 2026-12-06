import Proofs.SHA512Block.ARM64SeedUpdate
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Reference.SHA512Block (Word)

private def updateFrontEvents (pc sp ctx desc : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, desc + 8#64, 8⟩]⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨false, desc + 16#64, 8⟩]⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
    ⟨pc + 16#64, pc + 20#64, sp, sp, [⟨false, ctx + 64#64, 8⟩]⟩,
    ⟨pc + 20#64, pc + 24#64, sp, sp, []⟩,
    ⟨pc + 24#64, pc + 28#64, sp, sp, []⟩,
    ⟨pc + 28#64, pc + 32#64, sp, sp, [⟨true, ctx + 64#64, 8⟩]⟩,
    ⟨pc + 32#64, pc + 112#64, sp, sp, []⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem updateFront_observed (s : Arm64.State) (ready : UpdateFrontGrants s) :
    decodedEvents updateFrontCode s = updateFrontEvents s.pc s.sp (s.readReg64 .x0) (s.readReg64 .x1) := by
  obtain ⟨off, len, count, write, length, empty⟩ := ready
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte]
    at off len count write length empty
  have mask : Arm64.evalLogical .W64 .AND 0#64 127#64 Arm64.PState.zero = (0#64, none) := rfl
  simp (config := {decide := true}) [decodedEvents, updateFrontEvents, instructionObservation, dataAccesses,
    updateFrontCode, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.execLogicalImm,
    Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.execLdr, Arm64.execStr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    addWithCarry64_add, off, len, count, write, length, empty, mask, BitVec.add_assoc]

theorem updateFront_tracePublic {s t : Arm64.State} (a : UpdateFrontGrants s) (b : UpdateFrontGrants t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (ctx : s.readReg64 .x0 = t.readReg64 .x0) (descriptor : s.readReg64 .x1 = t.readReg64 .x1) :
    decodedEvents updateFrontCode s = decodedEvents updateFrontCode t := by
  rw [updateFront_observed s a, updateFront_observed t b, pc, sp, ctx, descriptor]

structure UpdateShortView (s out : Arm64.State) : Prop where
  pc : out.pc = s.pc + 24#64
  sp : out.sp = s.sp
  status : out.status = s.status

private def shortEvents (pc sp : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 24#64, sp, sp, []⟩]

set_option maxRecDepth 8192 in
theorem updateShort_observed (s : Arm64.State) (ready : s.readReg64 .x21 = 32#64) :
    UpdateShortView s (runDecoded updateShortCode s) ∧ decodedEvents updateShortCode s = shortEvents s.pc s.sp := by
  have length : s.regs.regs 21#5 = 32#64 := ready
  have gate : Arm64.evalBitfield .W64 .UBFM 0#64 32#64 7 63 = 0#64 := by decide +kernel
  constructor
  · constructor <;>
      simp (config := {decide := true}) [updateShortCode, runDecoded, Arm64.execInstWithSvc, Arm64.execBitfield,
        Arm64.State.readReg, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.State.writeReg,
        Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.write, length, gate, BitVec.add_assoc]
  · simp (config := {decide := true}) [decodedEvents, shortEvents, instructionObservation, dataAccesses,
      updateShortCode, Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.RegFile.read, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.RegFile.write, length, gate, BitVec.add_assoc]

theorem updateShort_tracePublic {s t : Arm64.State} (a : s.readReg64 .x21 = 32#64)
    (b : t.readReg64 .x21 = 32#64) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents updateShortCode s = decodedEvents updateShortCode t := by
  rw [(updateShort_observed s a).2, (updateShort_observed t b).2, pc, sp]

theorem updateTail_tracePublic {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents updateTailArgsCode s = decodedEvents updateTailArgsCode t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩, ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩]
  rw [pc, sp]

end Crypto.SHA512Block.ARM64
