import Proofs.BlsFpSignBit.ARMStandardBody
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFpSignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.BlsFpSignBit.Standard
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFpNeg.ARM64 (difference loadConstants)

private def loadEvents (pc stack pool : BitVec 64) : List InstructionObservation :=
  [⟨pc, pc + 4#64, stack, stack, [⟨false, stack, 8⟩, ⟨false, stack + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, stack, stack, [⟨false, stack + 16#64, 8⟩, ⟨false, stack + 24#64, 8⟩]⟩,
   ⟨pc + 8#64, pc + 12#64, stack, stack, [⟨false, stack + 32#64, 8⟩, ⟨false, stack + 40#64, 8⟩]⟩,
   ⟨pc + 12#64, pc + 16#64, stack, stack, []⟩,
   ⟨pc + 16#64, pc + 20#64, stack, stack, [⟨false, pool, 8⟩, ⟨false, pool + 8#64, 8⟩]⟩,
   ⟨pc + 20#64, pc + 24#64, stack, stack, [⟨false, pool + 16#64, 8⟩, ⟨false, pool + 24#64, 8⟩]⟩,
   ⟨pc + 24#64, pc + 28#64, stack, stack, [⟨false, pool + 32#64, 8⟩, ⟨false, pool + 40#64, 8⟩]⟩]

private def arithmeticEvents (pc stack : BitVec 64) : List InstructionObservation :=
  [⟨pc, pc + 4#64, stack, stack, []⟩,
   ⟨pc + 4#64, pc + 8#64, stack, stack, []⟩,
   ⟨pc + 8#64, pc + 12#64, stack, stack, []⟩,
   ⟨pc + 12#64, pc + 16#64, stack, stack, []⟩,
   ⟨pc + 16#64, pc + 20#64, stack, stack, []⟩,
   ⟨pc + 20#64, pc + 24#64, stack, stack, []⟩,
   ⟨pc + 24#64, pc + 28#64, stack, stack, []⟩,
   ⟨pc + 28#64, pc + 32#64, stack, stack, []⟩,
   ⟨pc + 32#64, pc + 36#64, stack, stack, []⟩,
   ⟨pc + 36#64, pc + 40#64, stack, stack, []⟩,
   ⟨pc + 40#64, pc + 44#64, stack, stack, []⟩,
   ⟨pc + 44#64, pc + 48#64, stack, stack, []⟩,
   ⟨pc + 48#64, pc + 52#64, stack, stack, []⟩]
def bodyEvents (pc stack pool output : BitVec 64) : List InstructionObservation :=
  loadEvents pc stack pool ++ arithmeticEvents (pc + 28#64) stack ++
    [⟨pc + 80#64, pc + 84#64, stack, stack, [⟨true, output, 8⟩]⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private theorem load_trace (s : State) (aligned : s.spAligned = true) (input : TableReads s.mem s.sp)
    (pool : TableReads s.mem (modulusPointer s)) :
    decodedEvents (loadInput ++ [locateModulus] ++ loadConstants) s =
      loadEvents s.pc s.sp (modulusPointer s) := by
  have i0 := input.first
  have i1 := input.second
  have i2 := input.third
  have i3 := input.fourth
  have i4 := input.fifth
  have i5 := input.sixth
  have p0 := pool.first
  have p1 := pool.second
  have p2 := pool.third
  have p3 := pool.fourth
  have p4 := pool.fifth
  have p5 := pool.sixth
  simp only [State.spAligned] at aligned
  simp only [modulusPointer_bits, BitVec.add_assoc, BitVec.reduceAdd] at p0 p1 p2 p3 p4 p5
  simp (config := {decide := true}) [loadEvents, loadInput, locateModulus, loadConstants, modulusPointer_bits,
    arm64ModulusDelta, decodedEvents, instructionObservation, dataAccesses, Arm64.MemWidth.bytes,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.Memory.readSized, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.spAligned, State.advancePC, State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x3,
    Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x16, aligned,
    i0, i1, i2, i3, i4, i5, p0, p1, p2, p3, p4, p5, BitVec.add_assoc]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private theorem arithmetic_trace (s : State) :
    decodedEvents (difference ++ compare ++ [readBorrow]) s = arithmeticEvents s.pc s.sp := by
  simp (config := {decide := true}) [arithmeticEvents, difference, compare, readBorrow, decodedEvents,
    instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.execAddSubCarry,
    Arm64.evalAddSub, Arm64.execCondSelect, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, State.setPC, State.setPState, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14,
    Arm64.Reg.xzr, BitVec.add_assoc]

private theorem emit_trace (s : State) (write : s.mem.canWrite (s.readReg64 .x19) 8 = true) :
    decodedEvents [emit] s = [⟨s.pc, s.pc + 4#64, s.sp, s.sp, [⟨true, s.readReg64 .x19, 8⟩]⟩] := by
  have allowed := write
  simp (config := {decide := true}) [State.readReg64, State.readReg, Arm64.Reg.x19, Arm64.RegFile.read] at allowed
  simp [emit, decodedEvents, instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execStr,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.Memory.writeSized, Arm64.MemWidth.bytes, State.readReg, State.readReg64, State.setPC,
    State.setMem, State.advancePC, Arm64.Reg.x19, Arm64.Reg.x9, Arm64.RegFile.read, allowed]

attribute [local irreducible] loaded arithmetic

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem body_trace (s : State) (aligned : s.spAligned = true) (input : TableReads s.mem s.sp)
    (pool : TableReads s.mem (modulusPointer s)) (write : s.mem.canWrite (s.readReg64 .x19) 8 = true) :
    decodedEvents body s = bodyEvents s.pc s.sp (modulusPointer s) (s.readReg64 .x19) := by
  have before := load_effect s aligned input pool
  have after := arithmetic_facts (loaded s)
  have grant : (arithmetic (loaded s)).mem.canWrite ((arithmetic (loaded s)).readReg64 .x19) 8 = true := by
    rw [after.memory, after.output, before.memory, before.output]
    exact write
  have split : body = (loadInput ++ [locateModulus] ++ loadConstants) ++
      ((difference ++ compare ++ [readBorrow]) ++ [emit]) := by
    simp only [body, List.append_assoc, List.singleton_append]
  have load : runDecoded (loadInput ++ [locateModulus] ++ loadConstants) s = loaded s := by
    unfold loaded
    rfl
  have run : runDecoded (difference ++ compare ++ [readBorrow]) (loaded s) = arithmetic (loaded s) := by
    unfold arithmetic
    rfl
  rw [split, decodedEvents_append, load_trace _ aligned input pool, load,
    decodedEvents_append, arithmetic_trace, run]
  rw [emit_trace _ grant, after.pc, after.stack, after.output, before.pc, before.stack, before.output]
  simp only [bodyEvents, BitVec.add_assoc, List.append_assoc]
  rfl

end Crypto.BlsFpSignBit.ARM64.StandardCall
