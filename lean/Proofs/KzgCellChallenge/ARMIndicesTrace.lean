import Proofs.KzgCellChallenge.ARMPrepareTrace

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def linearEvent (s : State) (offset : BitVec 64) (memory : List DataAccess) : InstructionObservation :=
  ⟨s.pc + offset, s.pc + offset + 4#64, s.sp, s.sp, memory⟩

def recordHeadEvents (s : State) : List InstructionObservation := [
  linearEvent s 0 [⟨false, s.readReg64 .x20 + 24#64, 8⟩],
  linearEvent s 4 [⟨false, indexAddress s 24#64, 8⟩],
  linearEvent s 8 [],
  linearEvent s 12 [⟨false, s.readReg64 .x20 + 32#64, 8⟩],
  linearEvent s 16 [⟨false, indexAddress s 32#64, 8⟩],
  linearEvent s 20 [],
  linearEvent s 24 [⟨true, s.readReg64 .x24, 8⟩, ⟨true, s.readReg64 .x24 + 8#64, 8⟩],
  linearEvent s 28 [⟨false, s.readReg64 .x20 + 40#64, 8⟩],
  linearEvent s 32 [],
  linearEvent s 36 []]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2200000 in
theorem record_head_events (s : State) (grants : CellStartGrants s) :
    decodedEvents cellStartCode s = recordHeadEvents s := by
  obtain ⟨ci, i, ct, t, low, high, cells⟩ := grants
  simp (config := {decide := true}) [indexAddress, recordHeader, indexWord, writeIndices,
    State.readReg64, RegFile.read] at ci i ct t low high cells
  simp (config := {decide := true}) [cellStartCode, recordHeadEvents, linearEvent, instructionObservation,
    decodedEvents, Crypto.ChaCha20.ARM64.execute, dataAccesses, pairSize, pairStep, indexAddress, recordHeader,
    execInstWithSvc, execLdr, execStp, execDataProc1, execMoveWide, execAddSubShift,
    evalAddSub, shiftVal, shift64, evalAddrMode, extendVal, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, MemWidth.bytes, Memory.readSized, Memory.writeSized, State.writeReg, State.readReg,
    State.readReg64, State.writeReg64, State.advancePC, State.setMem, RegFile.read, RegFile.write,
    ci, i, ct, t, low, high, cells, BitVec.add_assoc, addWithCarry64_add]

theorem record_head_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (request : s.readReg64 .x20 = t.readReg64 .x20) (cursor : s.readReg64 .x24 = t.readReg64 .x24)
    (commitment : indexAddress s 24#64 = indexAddress t 24#64) (cell : indexAddress s 32#64 = indexAddress t 32#64)
    (left : CellStartGrants s) (right : CellStartGrants t) :
    decodedEvents cellStartCode s = decodedEvents cellStartCode t := by
  rw [record_head_events s left, record_head_events t right]
  simp only [recordHeadEvents, linearEvent, request, cursor, commitment, cell, pc, sp]

end Crypto.Kzg.CellChallenge.ARM64
