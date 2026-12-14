import Proofs.BlsFp12Frobenius.ARMPublicControls

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def indexEvents (base sp : Word) (i : Fin 6) : List InstructionObservation :=
  [quiet (base + 48#64) sp, quiet (base + 52#64) sp,
   ⟨base + 56#64, base + 60#64, sp, sp, [⟨false, positionAddr base i, 2⟩]⟩,
   ⟨base + 60#64, base + 64#64, sp, sp, [⟨false, positionAddr base i + 2#64, 2⟩]⟩,
   quiet (base + 64#64) sp, quiet (base + 68#64) sp]

private theorem index_shift_raw (i : Fin 6) :
    BitVec.ofNat 64 i.val <<< 2 = BitVec.ofNat 64 (4 * i.val) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem index_events {base : Word} {initial s : Arm64.State} (i : Fin 6)
    (state : Pointers base initial s i.val) (pc : s.pc = base + 48#64)
    (reads : IndexReads base s i) :
    decodedEvents addresses s = indexEvents base (scratch initial) i := by
  have loadLoc : s.pc + BitVec.ofInt 64 (arm64PositionsDelta - 48) + (s.readReg64 .x22 <<< 2) =
      positionAddr base i := by
    have tableDelta : 48#64 + BitVec.ofInt 64 (arm64PositionsDelta - 48) =
        BitVec.ofInt 64 arm64PositionsDelta := by decide +kernel
    rw [pc, state.counter, index_shift_raw]
    rw [BitVec.add_assoc base 48#64 (BitVec.ofInt 64 (arm64PositionsDelta - 48)), tableDelta]
    rfl
  have rawLocation := loadLoc
  rw [pc, state.counter] at rawLocation
  simp only [BitVec.add_assoc] at rawLocation
  have rawDegree := congrArg (fun address : Word => address + 2#64) rawLocation
  simp only [BitVec.add_assoc] at rawDegree
  have counter := state.counter
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at counter
  obtain ⟨goodOffset, goodDegree, valueOffset, valueDegree⟩ := reads
  simp (config := {decide := true}) [indexEvents, quiet, addresses, decodedEvents,
    instructionObservation, dataAccesses, Crypto.Poly1305.ARM64.addImm, Arm64.execInstWithSvc,
    Arm64.execAddSubShift, Arm64.execAddSubImm, Arm64.execLdr, Arm64.evalAddSub,
    Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.setPC,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add,
    Arm64.MemWidth.bytes, state.stack, rawLocation, rawDegree, counter, goodOffset, goodDegree,
    valueOffset, valueDegree, pc, BitVec.add_assoc]

end Crypto.BlsFp12Frobenius.ARM64
