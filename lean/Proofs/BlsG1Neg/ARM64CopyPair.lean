import Proofs.BlsG1Neg.ARM64Code

namespace Crypto.BlsG1Neg.ARM64

open Crypto.ARM64.Imported

def copyPairMemory (m : Arm64.Memory) (src dst : BitVec 64) : Arm64.Memory :=
  (m.write64 dst (m.read64 src)).write64 (dst + 8#64) (m.read64 (src + 8#64))

def copyPairState (s : Arm64.State) : Arm64.State :=
  let src := s.readReg64 .x11
  let dst := s.readReg64 .x12
  s.setMem (copyPairMemory s.mem src dst)
    |>.writeReg64 .x9 (s.mem.read64 src)
    |>.writeReg64 .x10 (s.mem.read64 (src + 8#64))
    |>.writeReg64 .x11 (src + 16#64)
    |>.writeReg64 .x12 (dst + 16#64)
    |>.setPC (s.pc + 8#64)

set_option maxRecDepth 8192 in
theorem copy_pair (s : Arm64.State)
    (first : s.mem.canRead (s.readReg64 .x11) 8 = true)
    (second : s.mem.canRead (s.readReg64 .x11 + 8#64) 8 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 .x12) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x12 + 8#64) 8 = true) :
    runDecoded copyPair s = copyPairState s := by
  change s.mem.canRead (s.regs.regs 11#5) 8 = true at first
  change s.mem.canRead (s.regs.regs 11#5 + 8#64) 8 = true at second
  change s.mem.canWrite (s.regs.regs 12#5) 8 = true at writeFirst
  change s.mem.canWrite (s.regs.regs 12#5 + 8#64) 8 = true at writeSecond
  simp (config := {decide := true}) [copyPair, runDecoded, copyPairState, copyPairMemory,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.setMem,
    Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc,
    first, second, writeFirst, writeSecond]
  funext i
  by_cases a : i = 12#5 <;> by_cases b : i = 11#5 <;> by_cases c : i = 10#5 <;>
    by_cases d : i = 9#5 <;> simp [a, b, c, d]

end Crypto.BlsG1Neg.ARM64
