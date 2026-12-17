import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCapacity
import Proofs.KzgExtendedCells.ARMPad

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

structure GuardKept (s u : State) : Prop where
  memory : u.mem = s.mem
  stack : u.sp = s.sp
  status : u.status = s.status
  fixed : FixedCPU s u
  commitments : u.readReg64 .x19 = s.readReg64 .x19
  commitmentIndices : u.readReg64 .x20 = s.readReg64 .x20
  cellIndices : u.readReg64 .x21 = s.readReg64 .x21
  cells : u.readReg64 .x22 = s.readReg64 .x22
  proofs : u.readReg64 .x23 = s.readReg64 .x23
  dest : u.readReg64 .x24 = s.readReg64 .x24
  result : u.readReg64 .x25 = s.readReg64 .x25
  m : u.readReg64 .x26 = s.readReg64 .x26
  n : u.readReg64 .x27 = s.readReg64 .x27

theorem guard_kept (s : State) (read : s.mem.canRead (s.readReg64 .x24) 8 = true) :
    GuardKept s (guardRun s) := by
  rw [guardRun,enter_bytes,capacity_bytes]
  change s.mem.canRead (s.regs.regs 24#5) 8 = true at read
  constructor <;> try constructor
  all_goals simp (config := {decide := true}) [enterOps,capacityOps,runDecoded,execInstWithSvc,execAddSubImm,
    execAddSubShift,evalAddSub,execBitfield,evalBitfield,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,read,Reg.x24,Reg.x9]
  all_goals split <;> rfl

#print axioms guard_kept
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
