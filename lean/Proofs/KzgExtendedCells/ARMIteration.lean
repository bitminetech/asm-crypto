import Proofs.KzgExtendedCells.ARMWrapper
import Proofs.KzgExtendedCells.ARMFragments
import Proofs.ARM64.ImportedZeroPad

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2700000
namespace Crypto.Kzg.ExtendedCells.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add addWithCarry64_sub canWrite_write64)
open Crypto.ChaCha20.ARM64 (execute)

private theorem pred64 (x : Word) : (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1 := addWithCarry64_sub x 1

def padMem (s : State) :=
  (s.mem.write64 (s.readReg64 .x1) (s.mem.read64 (s.readReg64 .x0))).write64 (s.readReg64 .x9) 0

def paddedStep (s : State) :=
  ((((((s.writeReg64 .x11 (s.mem.read64 (s.readReg64 .x0))).writeReg64 .x0 (s.readReg64 .x0 + 8)).writeReg64
    .x1 (s.readReg64 .x1 + 8)).writeReg64 .x9 (s.readReg64 .x9 + 8)).writeReg64
    .x10 (s.readReg64 .x10 - 1)).setMem (padMem s)).setPC (s.pc + 28)

theorem pad_effect (s : State) (r : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (w : s.mem.canWrite (s.readReg64 .x1) 8 = true) (z : s.mem.canWrite (s.readReg64 .x9) 8 = true) :
    runDecoded padCode s = paddedStep s := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x9] at r w z
  simp (config := {decide := true}) [padCode,paddedStep,padMem,runDecoded,execute,execInstWithSvc,execLdr,execStr,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,State.writeReg,State.readReg,
    Memory.readSized,Memory.writeSized,execAddSubImm,evalAddSub,addWithCarry64_add,pred64,
    State.setMem,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.setPC,
    Reg.x0,Reg.x1,Reg.x9,Reg.x10,Reg.x11,Reg.xzr,r,w,z,canWrite_write64,BitVec.add_assoc]
  all_goals rfl

def advanced (s : State) :=
  (((s.writeReg64 .x19 (s.readReg64 .x19 + 32)).writeReg64 .x21 (s.readReg64 .x21 + 32)).writeReg64
    .x22 (s.readReg64 .x22 - 1)).setPC (s.pc + 12)

theorem next_effect (s : State) : runDecoded nextEncode s = advanced s := by
  simp (config := {decide := true}) [nextEncode,advanced,runDecoded,execute,execInstWithSvc,State.writeReg,
    State.readReg,execAddSubImm,evalAddSub,addWithCarry64_add,pred64,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.setPC,
    Reg.x19,Reg.x21,Reg.x22,BitVec.add_assoc]
  all_goals rfl

theorem init_effect (s : State) : runDecoded initEncode s = (s.writeReg64 .x22 8192).advancePC := by
  rfl

theorem pad_branch (s : State) : execute padBranch s =
    s.setPC (if s.readReg64 .x10 = 0 then s.pc + 4 else s.pc - 28) := by
  simp [padBranch,execute,execInstWithSvc,State.readReg,BitVec.sub_eq_add_neg]
  split <;> rfl

theorem next_branch (s : State) : execute encodeBranch s =
    s.setPC (if s.readReg64 .x22 = 0 then s.pc + 4 else s.pc - 24) := by
  simp [encodeBranch,execute,execInstWithSvc,State.readReg,BitVec.sub_eq_add_neg]
  split <;> rfl

end Crypto.Kzg.ExtendedCells.ARM64
