import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMOperations
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Capacity
import Proofs.KzgFrPow.ARMSetup

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
open Arm64 Crypto.ARM64.Imported
def guardRun (s : State) := runDecoded ((enter.drop 17) ++ capacity) s

theorem capacity_pc (s : State) (m n : Nat)
    (cm : 24 + 48 * m < 2^64) (cn : 24 + 8 * n < 2^64)
    (counts : s.readReg64 .x9 = BitVec.ofNat 64 m + BitVec.ofNat 64 n)
    (read : s.mem.canRead (s.readReg64 .x24) 8 = true) :
    (guardRun s).pc = s.pc +
      if (s.mem.read64 (s.readReg64 .x24)).toNat < 2097152 + 8192 * (m+n) then 396#64 else 20#64 := by
  simp only [← blocks_exact m n (s.mem.read64 (s.readReg64 .x24)) cm cn, ← counts]
  rw [guardRun,enter_bytes,capacity_bytes]
  change s.mem.canRead (s.regs.regs 24#5) 8 = true at read
  simp (config := {decide := true}) [enterOps,capacityOps,runDecoded,execInstWithSvc,execAddSubImm,
    execAddSubShift,evalAddSub,execBitfield,evalBitfield,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,read,Reg.x24,Reg.x9]
  all_goals split <;> simp_all

#print axioms capacity_pc
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
