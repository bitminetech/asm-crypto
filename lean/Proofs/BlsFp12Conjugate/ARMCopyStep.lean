import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.BlsFp12Conjugate.CopyMemory

namespace Crypto.BlsFp12Conjugate.ARM64

open Crypto.ARM64.Imported (runDecoded)

def pairSource (s : Arm64.State) : Word := s.readReg64 .x11
def pairTarget (s : Arm64.State) : Word := s.readReg64 .x12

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
    out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [pairSource, pairTarget, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.State.readReg64, Arm64.RegFile.read] at readLow readHigh writeLow writeHigh
  simp (config := {decide := true}) [copyPair, pairSource, pairTarget, runDecoded, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.execLdp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x19, Arm64.Reg.x20, BitVec.add_assoc,
    readLow, readHigh, writeLow, writeHigh]

end Crypto.BlsFp12Conjugate.ARM64
