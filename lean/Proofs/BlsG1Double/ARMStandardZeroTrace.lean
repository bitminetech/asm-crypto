import Proofs.BlsG1Double.ARMStandardSelectTrace

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG1Double.Standard.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

def scanEvents (pc sp src : Word) : List InstructionObservation :=
  [observation pc sp [], observation (pc+4#64) sp [],
   observation (pc+8#64) sp (pairAccesses false src),
   observation (pc+12#64) sp [], observation (pc+16#64) sp [],
   observation (pc+20#64) sp (pairAccesses false (src+16#64)),
   observation (pc+24#64) sp [], observation (pc+28#64) sp [],
   observation (pc+32#64) sp (pairAccesses false (src+32#64)),
   observation (pc+36#64) sp [], observation (pc+40#64) sp [],
   observation (pc+44#64) sp []]

theorem zero_trace (s : Arm64.State) (reads : TableReads s.mem (s.readReg64 .x20+96#64)) :
    decodedEvents zeroTest s = scanEvents s.pc s.sp (s.readReg64 .x20+96#64) := by
  obtain ⟨a,b,c,d,e,f⟩ := reads
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc,
    BitVec.reduceAdd, if_false] at a b c d e f
  simp (config := {decide := true}) [zeroTest, testPair, scanEvents, observation, pairAccesses,
    addImm, decodedEvents, instructionObservation, dataAccesses, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.MemWidth.bytes,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc, a,b,c,d,e,f]

theorem select_args_trace (s : Arm64.State) :
    decodedEvents selectArgs s = [observation s.pc s.sp [], observation (s.pc+4#64) s.sp [],
      observation (s.pc+8#64) s.sp []] := by
  simp (config := {decide := true}) [selectArgs, decodedEvents, observation, addImm, move,
    instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

end Crypto.BlsG1Double.Standard.ARM64
