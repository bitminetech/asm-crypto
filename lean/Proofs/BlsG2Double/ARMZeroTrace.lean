import Proofs.BlsG2Double.ARMZero
import Proofs.BlsG1Double.ARMSelectTrace

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Double.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsG1Double.ARM64 (observation pairAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

def scanEvents (pc sp src : Word) : List InstructionObservation :=
  [observation pc sp [],
   observation (pc + 4#64) sp [],
   observation (pc + 8#64) sp (pairAccesses false src),
   observation (pc + 12#64) sp [],
   observation (pc + 16#64) sp [],
   observation (pc + 20#64) sp (pairAccesses false (src + 16#64)),
   observation (pc + 24#64) sp [],
   observation (pc + 28#64) sp [],
   observation (pc + 32#64) sp (pairAccesses false (src + 32#64)),
   observation (pc + 36#64) sp [],
   observation (pc + 40#64) sp [],
   observation (pc + 44#64) sp (pairAccesses false (src + 48#64)),
   observation (pc + 48#64) sp [],
   observation (pc + 52#64) sp [],
   observation (pc + 56#64) sp (pairAccesses false (src + 64#64)),
   observation (pc + 60#64) sp [],
   observation (pc + 64#64) sp [],
   observation (pc + 68#64) sp (pairAccesses false (src + 80#64)),
   observation (pc + 72#64) sp [],
   observation (pc + 76#64) sp [],
   observation (pc + 80#64) sp []]

theorem zero_trace (s : Arm64.State) (reads : ZeroReads s) :
    decodedEvents zeroTest s = scanEvents s.pc s.sp (s.readReg64 .x20+192#64) := by
  have a := reads 0
  have b := reads 1
  have c := reads 2
  have d := reads 3
  have e := reads 4
  have f := reads 5
  have g := reads 6
  have h := reads 7
  have i := reads 8
  have j := reads 9
  have k := reads 10
  have l := reads 11
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 0#64) 8 = true at a
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 8#64) 8 = true at b
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 16#64) 8 = true at c
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 24#64) 8 = true at d
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 32#64) 8 = true at e
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 40#64) 8 = true at f
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 48#64) 8 = true at g
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 56#64) 8 = true at h
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 64#64) 8 = true at i
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 72#64) 8 = true at j
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 80#64) 8 = true at k
  change s.mem.canRead (s.regs.regs 20#5 + 192#64 + 88#64) 8 = true at l
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at a b c d e f g h i j k l
  simp (config := {decide := true}) [zeroTest, testPair, scanEvents, observation, pairAccesses,
    addImm, decodedEvents, instructionObservation, dataAccesses, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.MemWidth.bytes,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc, a,b,c,d,e,f,g,h,i,j,k,l]

theorem select_args_trace (s : Arm64.State) :
    decodedEvents selectArgs s = [observation s.pc s.sp [], observation (s.pc+4#64) s.sp [],
      observation (s.pc+8#64) s.sp [], observation (s.pc+12#64) s.sp []] := by
  simp (config := {decide := true}) [selectArgs, decodedEvents, observation, addImm, move,
    instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.execLogicalShift, Arm64.execMoveWide, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

end Crypto.BlsG2Double.ARM64
