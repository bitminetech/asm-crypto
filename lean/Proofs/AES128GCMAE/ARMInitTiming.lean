import Proofs.AES128GCMAE.ARMBlocks
import Proofs.Poly1305.ARM64AeadTraceFragments

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (stepEvents nextEvent traceWrites)

def zeroBlockTrace (pc sp : BitVec 64) : List InstructionObservation :=
  stepEvents pc sp [[], traceWrites sp [704#64, 712#64], traceWrites sp [736#64, 744#64], traceWrites sp [752#64, 760#64]]

def nonceBlockTrace (pc sp nonce blocks : BitVec 64) : List InstructionObservation :=
  stepEvents pc sp [[⟨false, nonce, 8⟩], [⟨false, nonce + 8#64, 4⟩], [],
    [⟨true, blocks + 16#64, 8⟩], [⟨true, blocks + 24#64, 4⟩], [⟨true, blocks + 28#64, 4⟩]]

def counterTrace (pc sp : BitVec 64) : List InstructionObservation :=
  stepEvents pc sp [[], [], [⟨true, sp + 800#64, 8⟩], [⟨true, sp + 808#64, 4⟩], [⟨true, sp + 812#64, 4⟩]]

def prepareBlockTrace (pc sp : BitVec 64) : List InstructionObservation :=
  stepEvents pc sp [[], traceWrites sp [768#64, 776#64], [], []]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3800000 in
theorem zero_blocks_trace (s : State) (grants : EmptyAccess s) :
    decodedEvents zeroBlocks s = zeroBlockTrace s.pc s.sp := by
  obtain ⟨first, second, fifth, sixth, seventh, eighth⟩ := grants
  simp only [blockArea, BitVec.add_assoc, BitVec.reduceAdd] at first second fifth sixth seventh eighth
  simp (config := {decide := true}) [decodedEvents, zeroBlockTrace, stepEvents, nextEvent, traceWrites,
    instructionObservation, dataAccesses, zeroBlocks, addOffset, zeroPair, execInstWithSvc, execAddSubImm,
    execStp, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Reg.x9, first, second, fifth, sixth, seventh, eighth, BitVec.add_assoc]

set_option maxRecDepth 9800 in
set_option maxHeartbeats 4600000 in
theorem nonce_blocks_trace (s : State) (grants : NonceAccess s) :
    decodedEvents nonceBlocks s = nonceBlockTrace s.pc s.sp (s.readReg64 .x20) (s.readReg64 .x9) := by
  obtain ⟨high, low, first, second, last⟩ := grants
  simp only [Reg.x9, Reg.x20] at high low first second last
  simp (config := {decide := true}) [decodedEvents, nonceBlockTrace, stepEvents, nextEvent, instructionObservation,
    dataAccesses, nonceBlocks, counterLiteral, execInstWithSvc, execLdr, execStr, execMoveWide,
    State.readReg, State.writeReg, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Memory.readSized, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x20, high, low, first, second, last,
    BitVec.add_assoc]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3400000 in
theorem counter_trace (s : State) (first : s.mem.canWrite (counterArea s) 8 = true)
    (second : s.mem.canWrite (counterArea s + 8#64) 4 = true) (last : s.mem.canWrite (counterArea s + 12#64) 4 = true) :
    decodedEvents dataCounter s = counterTrace s.pc s.sp := by
  simp only [counterArea, BitVec.add_assoc, BitVec.reduceAdd] at first second last
  simp (config := {decide := true}) [decodedEvents, counterTrace, stepEvents, nextEvent, instructionObservation,
    dataAccesses, dataCounter, addOffset, counterLiteral, execInstWithSvc, execAddSubImm, execStr, execMoveWide,
    evalAddSub, addWithCarry64_add, State.readReg, State.writeReg, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Reg.x9, Reg.x10, Reg.x11, Reg.x12, first, second, last, BitVec.add_assoc]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2200000 in
theorem prepare_blocks_trace (s : State) (low : s.mem.canWrite (hashArea s) 8 = true)
    (high : s.mem.canWrite (hashArea s + 8#64) 8 = true) :
    decodedEvents prepareEncryption s = prepareBlockTrace s.pc s.sp := by
  simp only [hashArea, BitVec.add_assoc, BitVec.reduceAdd] at low high
  simp (config := {decide := true}) [decodedEvents, prepareBlockTrace, stepEvents, nextEvent, traceWrites,
    instructionObservation, dataAccesses, prepareEncryption, addOffset, zeroPair, execInstWithSvc, execAddSubImm,
    execStp, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Reg.x0, Reg.x1, Reg.x9, low, high, BitVec.add_assoc]

def initialBlockEvents (base stack iv : BitVec 64) : List InstructionObservation :=
  ((zeroBlockTrace (base + 0x5c#64) stack ++ nonceBlockTrace (base + 0x6c#64) stack iv (stack + 704#64)) ++
    counterTrace (base + 0x84#64) stack) ++ prepareBlockTrace (base + 0x98#64) stack

end Crypto.AES128GCMAE.ARM64
