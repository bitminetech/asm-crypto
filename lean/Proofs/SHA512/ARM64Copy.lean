import Proofs.Poly1305.ARM64Replay
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.SHA512

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords)

def arm64CopyPair (offset : BitVec 64) : List Arm64.Instr :=
  [.ldp .W64 false .x10 .x11 (.Offset .x9 offset),
   .stp .W64 .x10 .x11 (.Offset .x0 offset)]

set_option maxHeartbeats 2500000 in
theorem arm64_copy_pair (s : Arm64.State) (offset : BitVec 64)
    (src0 : s.mem.canRead (s.readReg64 .x9 + offset) 8 = true)
    (src1 : s.mem.canRead (s.readReg64 .x9 + offset + 8#64) 8 = true)
    (dst0 : s.mem.canWrite (s.readReg64 .x0 + offset) 8 = true)
    (dst1 : s.mem.canWrite (s.readReg64 .x0 + offset + 8#64) 8 = true) :
    let src := s.readReg64 .x9 + offset
    let dst := s.readReg64 .x0 + offset
    let out := runDecoded (arm64CopyPair offset) s
    out.mem = (s.mem.write64 dst (s.mem.read64 src)).write64 (dst + 8#64) (s.mem.read64 (src + 8#64)) ∧
      out.readReg64 .x9 = s.readReg64 .x9 ∧ out.readReg64 .x0 = s.readReg64 .x0 ∧
      out.readReg64 .lr = s.readReg64 .lr ∧ out.pc = s.pc + 8#64 ∧ out.sp = s.sp ∧ out.status = s.status := by
  simp (config := {decide := true}) [Arm64.Reg.x0, Arm64.Reg.x9, BitVec.add_assoc] at src0 src1 dst0 dst1
  simp (config := {decide := true}) [arm64CopyPair, runDecoded, Arm64.execInstWithSvc, Arm64.execLdp,
    Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.lr,
    src0, src1, dst0, dst1, BitVec.add_assoc]

#print axioms arm64_copy_pair

end Crypto.SHA512
