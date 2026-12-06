import Proofs.AES128GCMAE.ARMArguments
import Proofs.AES128GCMAE.ARMLengths
import Proofs.Poly1305.ARM64AeadTraceFragments

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (stepEvents nextEvent traceWrites)

def aadSetupEvents (pc stack aad : BitVec 64) : List InstructionObservation :=
  stepEvents pc stack [[⟨false, aad + 8#64, 8⟩], [], [⟨false, aad + 16#64, 8⟩], [], [], [], []]

def hashCiphertextEvents (pc stack : BitVec 64) : List InstructionObservation :=
  stepEvents pc stack [[], [], [], []]

def hashLengthEvents (pc stack aad : BitVec 64) : List InstructionObservation :=
  stepEvents pc stack [[⟨false, aad + 16#64, 8⟩], [], [], [], [], [], traceWrites stack [784#64, 792#64],
    [], [], [], [], []]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2900000 in
theorem aad_setup_trace (s : State) (offset : s.mem.canRead (associatedHeader s) 8 = true)
    (length : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true) :
    decodedEvents setAssociated s = aadSetupEvents s.pc s.sp (s.readReg64 .x22) := by
  simp only [associatedHeader, Reg.x22] at offset length
  simp (config := {decide := true}) [setAssociated, addOffset, addRegisters, move, aadSetupEvents,
    decodedEvents, stepEvents, nextEvent, instructionObservation, dataAccesses, execInstWithSvc,
    execAddSubImm, execLdr, evalAddSub, addWithCarry64_add, evalLogical, State.readReg,
    State.writeReg, shiftVal, shift64, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    Memory.readSized, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x9, Reg.x10, Reg.x22, offset, length, BitVec.add_assoc]

theorem hash_ciphertext_setup_trace (s : State) :
    decodedEvents hashCiphertext s = hashCiphertextEvents s.pc s.sp := by rfl

set_option maxRecDepth 10750 in
set_option maxHeartbeats 3900000 in
theorem hash_lengths_setup_trace (s : State) (read : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true)
    (first : s.mem.canWrite (lengthsBase s) 8 = true) (second : s.mem.canWrite (lengthsBase s + 8#64) 8 = true) :
    decodedEvents hashLengths s = hashLengthEvents s.pc s.sp (s.readReg64 .x22) := by
  simp only [Reg.x22] at read
  simp only [lengthsBase, BitVec.add_assoc, BitVec.reduceAdd] at first second
  simp (config := {decide := true}) [hashLengths, addOffset, move, decodedEvents, hashLengthEvents, stepEvents, nextEvent,
    traceWrites, instructionObservation, dataAccesses, execInstWithSvc,
    execAddSubImm, execLdr, execBitfield, execDataProc1, execStp, execMoveWide,
    evalBitfield, evalAddSub, evalLogical, addWithCarry64_add, State.readReg, State.writeReg, shiftVal, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    MemWidth.bytes, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x9, Reg.x10, Reg.x11, Reg.x22, Reg.x24,
    read, first, second, BitVec.add_assoc]

end Crypto.AES128GCMAE.ARM64
