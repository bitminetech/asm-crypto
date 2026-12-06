import Proofs.SHA512Block.ARM64SeedFinalPrepare
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.Reference.SHA512Block (Word)

private def padMarkerEvents (pc sp ctx buffer : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, ctx + 64#64, 8⟩]⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩, ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, [⟨true, buffer + 32#64, 1⟩]⟩,
    ⟨pc + 16#64, pc + 20#64, sp, sp, []⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem seedMarker_observes (s : Arm64.State) (a : SeedMarkerGrants s) :
    decodedEvents seedMarkerCode s = padMarkerEvents s.pc s.sp (s.readReg64 .x19) (s.readReg64 .x21) := by
  obtain ⟨count, r, w⟩ := a
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at count r w
  have mask : Arm64.evalLogical .W64 .AND 32#64 127#64 Arm64.PState.zero = (32#64, none) := rfl
  simp (config := {decide := true}) [decodedEvents, padMarkerEvents, seedMarkerCode, instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execMoveWide,
    Arm64.execLogicalImm, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.extendVal, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, count, r, w, mask, BitVec.add_assoc]

theorem seedMarker_tracePublic {s t : Arm64.State} (a : SeedMarkerGrants s) (b : SeedMarkerGrants t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (context : s.readReg64 .x19 = t.readReg64 .x19)
    (buffer : s.readReg64 .x21 = t.readReg64 .x21) :
    decodedEvents seedMarkerCode s = decodedEvents seedMarkerCode t := by
  rw [seedMarker_observes s a, seedMarker_observes t b, pc, sp, context, buffer]

private def skipEvents (pc sp : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
    ⟨pc + 8#64, pc + 48#64, sp, sp, []⟩]

private theorem seedSkip_observes (s : Arm64.State) (index : s.readReg64 .x9 = 32#64) :
    decodedEvents seedSkipCode s = skipEvents s.pc s.sp := by
  have count : s.regs.regs 9#5 = 32#64 := index
  have test : Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 32#64 (~~~112#64) true).2 = true := by decide +kernel
  have mask : Arm64.evalLogical .W64 .AND 32#64 127#64 Arm64.PState.zero = (32#64, none) := rfl
  simp (config := {decide := true}) [decodedEvents, skipEvents, seedSkipCode, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execLogicalImm, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setPState, Arm64.RegFile.read, Arm64.RegFile.write,
    count, mask, test, BitVec.add_assoc]

theorem seedSkip_tracePublic {s t : Arm64.State} (a : s.readReg64 .x9 = 32#64) (b : t.readReg64 .x9 = 32#64)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) : decodedEvents seedSkipCode s = decodedEvents seedSkipCode t := by
  rw [seedSkip_observes s a, seedSkip_observes t b, pc, sp]

theorem seedLength_tracePublic {img s t u v x y} (a : Replay img s seedLengthCode x u)
    (b : Replay img t seedLengthCode y v) (agree : PublicRegisters [19#5, 21#5] s t) : x = y :=
  (replay_public a b agree (by intro impossible; contradiction) (by decide +kernel)).1

end Crypto.SHA512Block.ARM64
