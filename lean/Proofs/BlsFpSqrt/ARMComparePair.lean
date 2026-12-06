import Proofs.BlsFpSqrt.ARMCode
import Proofs.BlsG1Neg.ARM64CopyPair
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFpSqrt.ARM64

open Arm64 Crypto.ARM64.Imported

abbrev Word := BitVec 64

def comparePair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x13 16),
   .ldp .W64 false .x11 .x12 (.PostIndex .x14 16),
   .logicalShift .W64 .EOR .x9 .x9 .x11 .LSL 0,
   .logicalShift .W64 .EOR .x10 .x10 .x12 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x9 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x10 .LSL 0]

def compareHead : List Instr := slice 0x44 0x50
def compareEnd : List Instr := slice 0x98 0x9c

theorem compare_shape : compare = compareHead ++ comparePair ++ comparePair ++ comparePair ++ compareEnd := by
  decide +kernel

def diff (m : Memory) (l r : Word) : Word := m.read64 l ^^^ m.read64 r

structure ComparedPair (s out : State) : Prop where
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  destination : out.readReg64 .x19 = s.readReg64 .x19
  source : out.readReg64 .x20 = s.readReg64 .x20
  link : out.readReg64 .lr = s.readReg64 .lr
  live : out.status = s.status
  pc : out.pc = s.pc + 24#64
  left : out.readReg64 .x13 = s.readReg64 .x13 + 16#64
  right : out.readReg64 .x14 = s.readReg64 .x14 + 16#64
  difference : out.readReg64 .x15 = s.readReg64 .x15 |||
    diff s.mem (s.readReg64 .x13) (s.readReg64 .x14) |||
    diff s.mem (s.readReg64 .x13 + 8#64) (s.readReg64 .x14 + 8#64)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem compare_pair (s : State)
    (left0 : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (left1 : s.mem.canRead (s.readReg64 .x13 + 8#64) 8 = true)
    (right0 : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (right1 : s.mem.canRead (s.readReg64 .x14 + 8#64) 8 = true) :
    ComparedPair s (runDecoded comparePair s) := by
  change s.mem.canRead (s.regs.regs 13#5) 8 = true at left0
  change s.mem.canRead (s.regs.regs 13#5 + 8#64) 8 = true at left1
  change s.mem.canRead (s.regs.regs 14#5) 8 = true at right0
  change s.mem.canRead (s.regs.regs 14#5 + 8#64) 8 = true at right1
  constructor <;>
    simp (config := {decide := true}) [comparePair, runDecoded, diff, execInstWithSvc,
      execLdp, execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.writeReg,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
      Memory.readSized, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc, left0, left1, right0, right1]

open Crypto.HMACSHA256.ARM64 (decodedEvents)

def comparePairEvents (pc sp src dst : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, src, 8⟩, ⟨false, src + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, dst, 8⟩, ⟨false, dst + 8#64, 8⟩]⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩,
   ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
   ⟨pc + 16#64, pc + 20#64, sp, sp, []⟩,
   ⟨pc + 20#64, pc + 24#64, sp, sp, []⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem compare_pair_events (s : State)
    (left0 : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (left1 : s.mem.canRead (s.readReg64 .x13 + 8#64) 8 = true)
    (right0 : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (right1 : s.mem.canRead (s.readReg64 .x14 + 8#64) 8 = true) :
    decodedEvents comparePair s = comparePairEvents s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x14) := by
  change s.mem.canRead (s.regs.regs 13#5) 8 = true at left0
  change s.mem.canRead (s.regs.regs 13#5 + 8#64) 8 = true at left1
  change s.mem.canRead (s.regs.regs 14#5) 8 = true at right0
  change s.mem.canRead (s.regs.regs 14#5 + 8#64) 8 = true at right1
  simp (config := {decide := true}) [comparePair, comparePairEvents, decodedEvents, instructionObservation, dataAccesses, execInstWithSvc,
      execLdp, execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.writeReg,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
      Memory.readSized, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc, left0, left1, right0, right1]

end Crypto.BlsFpSqrt.ARM64
