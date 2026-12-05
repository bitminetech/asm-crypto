import Proofs.BlsFpFromBytes64.ARMCode
import Proofs.ARM64.ImportedZeroPad

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64)
open Crypto.Poly1305.ARM64 (addImm)

def zeroedMemory (s : State) : Memory :=
  (((s.mem.write64 (s.sp + 64#64) 0#64).write64 (s.sp + 72#64) 0#64).write64
    (s.sp + 80#64) 0#64).write64 (s.sp + 88#64) 0#64

def zeroed (s : State) : State :=
  ((s.setMem (zeroedMemory s)).writeReg64 .x12 (s.sp + 96#64)).setPC (s.pc + 12#64)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
theorem zero_effect (s : State)
    (w0 : s.mem.canWrite (s.sp + 64#64) 8 = true)
    (w1 : s.mem.canWrite (s.sp + 72#64) 8 = true)
    (w2 : s.mem.canWrite (s.sp + 80#64) 8 = true)
    (w3 : s.mem.canWrite (s.sp + 88#64) 8 = true) :
    runDecoded clearUpper s = zeroed s := by
  simp (config := {decide := true}) [clearUpper, zeroed, zeroedMemory, addImm, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, execStp, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC,
    State.setMem, State.setPC, RegFile.read, RegFile.write, Memory.writeSized, addWithCarry64_add,
    BitVec.add_assoc, BitVec.reduceAdd, w0, w1, w2, w3, canWrite_write64]
  funext i
  by_cases same : i = 12#5 <;> simp [same]

end Crypto.BlsFpFromBytes64.ARM64
