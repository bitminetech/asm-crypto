import Proofs.KzgChallenge.ARMPassed
import Proofs.HMACSHA256.ARM64Ranges

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Crypto.Kzg.Challenge.ARM64.Qualified
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents branch_step)

theorem capacity_events (s : State)
    (read : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    decodedEvents checkOps s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, [⟨false, s.readReg64 .x2, 8⟩]⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 12#64, s.pc + 16#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 16#64, (runDecoded checkOps s).pc, s.sp, s.sp, []⟩] := by
  change s.mem.canRead (s.regs.regs 2#5) 8 = true at read
  simp only [checkOps, decodedEvents, runDecoded, instructionObservation, compare, branch_step]
  simp (config := {decide := true}) [dataAccesses, Arm64.execInstWithSvc,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.Memory.readSized, Arm64.MemWidth.bytes, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.State.setPState, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x2, read, BitVec.add_assoc]

end Crypto.Kzg.Challenge.ARM64.Qualified
