import Proofs.BlsFp2Sqrt.ARMCheckTrace

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ChaCha20.ARM64 (execute)

def zeroPrefix : List Instr := checkZero.take 2

def zeroScanned (s : State) : State :=
  s.writeReg64 .x13 (s.readReg64 .x13 + 8#64)
    |>.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x13))
    |>.writeReg64 .x15 (s.readReg64 .x15 ||| s.mem.read64 (s.readReg64 .x13))
    |>.setPC (s.pc + 8#64)

theorem zero_prefix_state (s : State) (read : s.mem.canRead (s.readReg64 .x13) 8 = true) :
    runDecoded zeroPrefix s = zeroScanned s := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at read
  simp (config := {decide := true}) [zeroScanned, zeroPrefix, checkZero, loadAdvance, accumulate,
    runDecoded, execInstWithSvc, execLdr, execLogicalShift, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, evalLogical, shiftVal, shift64, Memory.readSized,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    RegFile.read, RegFile.write, read, BitVec.add_assoc]

theorem zero_step (s : State) (read : s.mem.canRead (s.readReg64 .x13) 8 = true) :
    runDecoded checkZero s =
      ((zeroScanned s).writeReg64 .x16 (s.readReg64 .x16 - 1#64)).setPC
        (if s.readReg64 .x16 = 1#64 then s.pc + 16#64 else s.pc) := by
  rw [show checkZero = zeroPrefix ++ tail (-12#64) by decide +kernel, run_append,
    zero_prefix_state s read, tail_state]
  have counter : (zeroScanned s).readReg64 .x16 = s.readReg64 .x16 := rfl
  have pc : (zeroScanned s).pc = s.pc + 8#64 := rfl
  rw [counter, pc]
  split <;> simp [BitVec.add_assoc]

def zeroEvents (pc sp ptr : BitVec 64) (last : Bool) : List InstructionObservation :=
  [checkEvent pc sp [⟨false, ptr, 8⟩],
   checkEvent (pc + 4#64) sp, checkEvent (pc + 8#64) sp,
   ⟨pc + 12#64, if last then pc + 16#64 else pc, sp, sp, []⟩]

theorem zero_trace (s : State) (read : s.mem.canRead (s.readReg64 .x13) 8 = true) :
    decodedEvents checkZero s =
      zeroEvents s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x16 == 1#64) := by
  have full := congrArg State.pc (zero_step s read)
  let after := runDecoded zeroPrefix s
  let dec := execute decrement after
  have atAfter : after.pc = s.pc + 8#64 := by rw [show after = _ from zero_prefix_state s read]; rfl
  have spAfter : after.sp = s.sp := by rw [show after = _ from zero_prefix_state s read]; rfl
  have atDec : dec.pc = s.pc + 12#64 := by
    change (execute decrement after).pc = _
    rw [decrement_state]
    change after.pc + 4#64 = _
    rw [atAfter, BitVec.add_assoc]
    rfl
  have spDec : dec.sp = s.sp := by
    change (execute decrement after).sp = _
    rw [decrement_state]
    exact spAfter
  have spBranch : (execute (repeatLoop (-12#64)) dec).sp = s.sp := by
    rw [branch_state]
    exact spDec
  have pcBranch : (execute (repeatLoop (-12#64)) dec).pc =
      if s.readReg64 .x16 = 1#64 then s.pc + 16#64 else s.pc := full
  have prefixEvents : decodedEvents zeroPrefix s = (zeroEvents s.pc s.sp (s.readReg64 .x13) false).take 2 := by
    simp (config := {decide := true}) [State.readReg64, RegFile.read] at read
    simp (config := {decide := true}) [zeroPrefix, checkZero, loadAdvance, accumulate,
      zeroEvents, checkEvent, decodedEvents, instructionObservation, dataAccesses, execute,
      execInstWithSvc, execLdr, execLogicalShift, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, evalLogical, shiftVal, shift64, Memory.readSized, MemWidth.bytes,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
      RegFile.read, RegFile.write, read, BitVec.add_assoc]
  rw [show checkZero = zeroPrefix ++ tail (-12#64) by decide +kernel, decodedEvents_append, prefixEvents]
  change _ ++ [instructionObservation decrement after, instructionObservation (repeatLoop (-12#64)) dec] = _
  simp only [instructionObservation, dataAccesses, decrement, repeatLoop]
  change _ ++ ([⟨after.pc, dec.pc, after.sp, dec.sp, []⟩,
    ⟨dec.pc, _, dec.sp, _, []⟩] : List InstructionObservation) = _
  rw [atAfter, spAfter, atDec, spDec]
  change _ ++ ([_, ⟨_, (execute (repeatLoop (-12#64)) dec).pc, _,
    (execute (repeatLoop (-12#64)) dec).sp, []⟩] : List InstructionObservation) = _
  rw [pcBranch, spBranch]
  by_cases last : s.readReg64 .x16 = 1#64 <;> simp [zeroEvents, checkEvent, last, BitVec.add_assoc]

end Crypto.BlsFp2Sqrt.ARM64
