import Proofs.BlsAggregateKeys.ARMIterate
import Proofs.BlsFp12Conjugate.CopyMemory

namespace Crypto.BlsAggregateKeys.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (Word)

open Arm64

def copyPair : List Instr := [.ldp .W64 false .x12 .x13 (.PostIndex .x9 16),
  .stp .W64 .x12 .x13 (.PostIndex .x10 16)]
def copyStart : List Instr := [Crypto.Poly1305.ARM64.addImm .x9 .sp 288,
  Crypto.Poly1305.ARM64.addImm .x10 .sp 0,.moveWide .W64 .MOVZ .x11 9 0]
def subOne : Instr := .addSubImm .W64 .SUBS .x11 .x11 1 false
def repeatPair : List Instr := copyPair ++ [subOne,.bCond .NE (-12#64)]

theorem copy_bytes : copyNext = copyStart ++ repeatPair := by decide +kernel

theorem copy_sites :
    Crypto.Poly1305.ARM64.checkStraightLine wrapper 172 copyStart = true ∧
    Crypto.Poly1305.ARM64.checkStraightLine wrapper 184 repeatPair = true := by decide +kernel

def pairSource (s : Arm64.State) : Word := s.readReg64 .x9
def pairTarget (s : Arm64.State) : Word := s.readReg64 .x10

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem copy_pair (s : Arm64.State)
    (readLow : s.mem.canRead (pairSource s) 8 = true)
    (readHigh : s.mem.canRead (pairSource s + 8#64) 8 = true)
    (writeLow : s.mem.canWrite (pairTarget s) 8 = true)
    (writeHigh : s.mem.canWrite (pairTarget s + 8#64) 8 = true) :
    let out := runDecoded copyPair s
    out.mem = (s.mem.write64 (pairTarget s) (s.mem.read64 (pairSource s))).write64
      (pairTarget s + 8#64) (s.mem.read64 (pairSource s + 8#64)) ∧
    pairSource out = pairSource s + 16#64 ∧ pairTarget out = pairTarget s + 16#64 ∧
    out.pc = s.pc + 8#64 ∧ out.status = s.status ∧ out.sp = s.sp ∧
    out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
    out.readReg64 .x22 = s.readReg64 .x22 ∧ out.readReg64 .x11 = s.readReg64 .x11 := by
  simp (config := {decide := true}) [pairSource, pairTarget, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.State.readReg64, Arm64.RegFile.read] at readLow readHigh writeLow writeHigh
  simp (config := {decide := true}) [copyPair, pairSource, pairTarget, runDecoded, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.execLdp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x19, Arm64.Reg.x20, BitVec.add_assoc,
    readLow, readHigh, writeLow, writeHigh]


theorem vector_start (s : State) :
    let t := runDecoded copyStart s
    pairSource t = s.sp + 288#64 ∧ pairTarget t = s.sp ∧ t.readReg64 .x11 = 9#64 ∧
    t.pc = s.pc + 12#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 := by
  simp (config := {decide := true}) [copyStart,pairSource,pairTarget,runDecoded,execInstWithSvc,
    Crypto.Poly1305.ARM64.addImm,execMoveWide,execAddSubImm,evalAddSub,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,RegFile.read,
    RegFile.write,Crypto.ARM64.Imported.addWithCarry64_add,BitVec.add_assoc]

theorem lower_count (s : State) :
    let t := runDecoded [subOne] s
    t.readReg64 .x11 = s.readReg64 .x11 - 1#64 ∧
    pairSource t = pairSource s ∧ pairTarget t = pairTarget s ∧
    t.pc = s.pc + 4#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧ t.pstate.z = (s.readReg64 .x11 - 1#64 == 0#64) := by
  simp (config := {decide := true}) [subOne,pairSource,pairTarget,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,State.setPState,RegFile.read,
    RegFile.write]
  simp [AddWithCarry64,BitVec.truncate_eq_setWidth,BitVec.setWidth_add]
  bv_kernel

end Crypto.BlsAggregateKeys.ARM64
