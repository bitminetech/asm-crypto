import Proofs.AES128GCMAE.ARMFragments

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

def lengthsBase (s : State) : BitVec 64 := s.sp + 784#64

def lengthWords (s : State) : Memory :=
  let first := rev64 (s.mem.read64 (s.readReg64 .x22 + 16#64) <<< 3)
  let second := rev64 (s.readReg64 .x24 <<< 3)
  (s.mem.write64 (lengthsBase s) first).write64 (lengthsBase s + 8#64) second

set_option maxRecDepth 9500 in
set_option maxHeartbeats 4000000 in
theorem lengths_arguments (s : State)
    (read : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true)
    (first : s.mem.canWrite (lengthsBase s) 8 = true)
    (second : s.mem.canWrite (lengthsBase s + 8#64) 8 = true) :
    let out := runDecoded hashLengths s
    out.readReg64 .x0 = s.sp + 768#64 ∧ out.readReg64 .x1 = s.sp + 704#64 ∧
      out.readReg64 .x2 = lengthsBase s ∧ out.readReg64 .x3 = 16#64 ∧
      out.mem = lengthWords s ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 48#64 := by
  simp only [Reg.x22] at read
  simp only [lengthsBase, BitVec.add_assoc, BitVec.reduceAdd] at first second
  simp (config := {decide := true}) [hashLengths, addOffset, move, lengthWords, lengthsBase, runDecoded,
    execInstWithSvc, execAddSubImm, execLdr, execBitfield, execDataProc1, execStp, execMoveWide,
    evalBitfield, evalAddSub, evalLogical, addWithCarry64_add, State.readReg, State.writeReg, shiftVal, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    MemWidth.bytes, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x9, Reg.x10, Reg.x11, Reg.x22, Reg.x24,
    read, first, second, BitVec.add_assoc]

end Crypto.AES128GCMAE.ARM64
