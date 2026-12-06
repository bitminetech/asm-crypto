import Proofs.Ed25519PublicKey.ARM64PowerProbe
import Proofs.Ed25519PublicKey.ARM64PointSelectTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Reference.SHA512Block (Word)
open Crypto.X25519.Invert (exponent)
open Crypto.X25519.Invert.ARM64 (variableShift skipProduct shift_effect skip_effect)
open Crypto.SHA512Block.RISCV64 (wordOffset)

def powerProbeEvents (pc sp addr : Word) (i : Fin 255) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, addr, 8⟩]⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩,
    ⟨pc + 12#64, pc + (if exponent.testBit i.val then 16#64 else 32#64), sp, sp, []⟩]

private theorem scaledIndex (i : Fin 255) :
    ((BitVec.ofNat 64 i.val >>> (6 : Nat)) <<< (3 : Nat)) = wordOffset (i.val / 64) := by
  revert i
  decide +kernel

set_option maxRecDepth 8192 in
theorem powerProbe_observes (s : Arm64.State) (i : Fin 255) (ready : PowerProbeInput s i) :
    observeDecoded powerProbe s = powerProbeEvents s.pc s.sp (exponentAddress s i) i := by
  let index : Arm64.Instr := .bitfield .W64 .UBFM .x10 .x20 6 63
  let load : Arm64.Instr := .ldr .W64 .X64 false .x9 (.RegOffset .x21 .x10 .UXTX 3)
  let afterIndex := execute index s
  let afterLoad := powerLoaded s
  let afterShift := powerShifted s
  let afterBranch := powerChosen s
  have indexReg : s.regs.regs 20#5 = BitVec.ofNat 64 i.val := ready.index
  have access : dataAccesses load afterIndex = [⟨false, exponentAddress s i, 8⟩] := by
    simp (config := {decide := true}) [load, afterIndex, index, dataAccesses, execute, Arm64.execInstWithSvc,
      Arm64.execBitfield, Arm64.evalBitfield, Arm64.evalAddrMode, Arm64.extendVal, Arm64.State.readReg64,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.MemWidth.bytes, indexReg, exponentAddress, scaledIndex]
  have grant := ready.read
  simp (config := {decide := true}) [exponentAddress, Arm64.State.readReg64, Arm64.RegFile.read] at grant
  have loadedSP : afterLoad.sp = s.sp := by
    simp (config := {decide := true}) [afterLoad, powerLoaded, powerProbeLoad, powerProbe,
      Crypto.ARM64.Imported.runDecoded, Arm64.execInstWithSvc, Arm64.execBitfield,
      Arm64.evalBitfield, Arm64.execLdr, Arm64.evalAddrMode, Arm64.extendVal, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.readReg, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.State.setStatus, indexReg, scaledIndex, grant]
  have loadPC : afterLoad.pc = s.pc + 8#64 := (powerLoaded_effect s i ready).pc
  have shiftSP : afterShift.sp = s.sp := by
    unfold afterShift powerShifted
    rw [shift_effect]
    exact loadedSP
  have shiftPC : afterShift.pc = s.pc + 12#64 := by
    unfold afterShift powerShifted
    rw [shift_effect]
    change afterLoad.pc + 4#64 = _
    rw [loadPC, BitVec.add_assoc]
    rfl
  have branchSP : afterBranch.sp = s.sp := by
    unfold afterBranch powerChosen
    rw [skip_effect]
    split <;> exact shiftSP
  have branchPC := (powerChosen_effect s i ready).1
  change [instructionObservation index s, instructionObservation load afterIndex,
    instructionObservation variableShift afterLoad, instructionObservation skipProduct afterShift] = _
  simp only [instructionObservation]
  change [⟨s.pc, afterIndex.pc, s.sp, afterIndex.sp, []⟩,
    ⟨afterIndex.pc, afterLoad.pc, afterIndex.sp, afterLoad.sp, dataAccesses load afterIndex⟩,
    ⟨afterLoad.pc, afterShift.pc, afterLoad.sp, afterShift.sp, []⟩,
    ⟨afterShift.pc, afterBranch.pc, afterShift.sp, afterBranch.sp, []⟩] = powerProbeEvents s.pc s.sp (exponentAddress s i) i
  rw [access, loadPC, loadedSP, shiftPC, shiftSP, branchSP, branchPC]
  rfl

theorem powerProbe_public {s t : Arm64.State} (i : Fin 255) (left : PowerProbeInput s i)
    (right : PowerProbeInput t i) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (constant : s.readReg64 .x21 = t.readReg64 .x21) :
    observeDecoded powerProbe s = observeDecoded powerProbe t := by
  rw [powerProbe_observes s i left, powerProbe_observes t i right, pc, sp, exponentAddress, exponentAddress, constant]

end Crypto.Ed25519.PublicKey.ARM64
