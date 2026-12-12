import Proofs.BlsKeyValidate.ARMReturn
import Proofs.BlsKeyValidate.ARMTrace
import Proofs.BlsFp2Sgn0.ARMBody

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

namespace Crypto.BlsKeyValidate.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG1Uncompress.ARM64 (setupEvents)

def flagCode : List Instr := publish.take 3
def flagState (s : State) : State := runDecoded flagCode s

private theorem zero_cmp (w : BitVec 64) :
    (Arm64.AddWithCarry64 w 18446744073709551615#64 true).2.z = (w == 0#64) := by
  have same : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 w)) = w := by
    bv_kernel
  simp [Arm64.AddWithCarry64, same]

structure Published (s : State) : Prop where
  memory : (flagState s).mem = s.mem.write64 (s.readReg64 .x20)
    (if s.readReg64 .x0 = 0 then 1 else 0)
  stack : (flagState s).sp = s.sp
  pc : (flagState s).pc = s.pc + 12#64
  live : (flagState s).status = s.status
  events : decodedEvents flagCode s =
    setupEvents s.sp s.pc 2 ++
      [⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, [⟨true, s.readReg64 .x20, 8⟩]⟩]

theorem publish_effect (s : State) (write : s.mem.canWrite (s.readReg64 .x20) 8 = true) :
    Published s := by
  simp (config := {decide := true}) only [State.readReg64, State.readReg, Arm64.Reg.x20,
    Arm64.RegFile.read, BitVec.reduceBEq, if_false] at write
  constructor <;>
    simp (config := {decide := true}) [flagState, flagCode, publish, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execCondSelect, Arm64.ConditionHolds,
      Arm64.execStr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.Memory.writeSized, State.setPState, State.setMem, State.readReg,
      State.writeReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x20,
      Arm64.Reg.xzr, zero_cmp, BitVec.add_assoc, write, decodedEvents, setupEvents,
      instructionObservation, dataAccesses]

end Crypto.BlsKeyValidate.ARM64
