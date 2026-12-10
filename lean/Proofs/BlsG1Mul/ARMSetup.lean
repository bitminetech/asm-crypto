import Proofs.BlsG1Mul.ARMInspect
import Proofs.BlsG1Mul.ARMSelect

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

def setupCode : List Instr :=
  [.logicalImm .W64 .AND .x10 .x10 1,
   .addSubImm .W64 .ADD .x14 .sp 144 false,
   .moveWide .W64 .MOVZ .x13 0 0]

theorem setup_code :
    ((Crypto.BlsG1MulImage.arm64Instructions.drop 62).take 3).mapM Crypto.Keccak256.ARM64.decodeChunk = some setupCode := by
  decide +kernel

structure SetupView (s out : State) : Prop where
  bit : out.readReg64 .x10 = if (s.readReg64 .x10).getLsbD 0 then 1#64 else 0#64
  cursor : out.readReg64 .x13 = 0#64
  scratch : out.readReg64 .x14 = s.sp + 144#64
  index : out.readReg64 .x21 = s.readReg64 .x21
  scalar : out.readReg64 .x22 = s.readReg64 .x22
  point : out.readReg64 .x20 = s.readReg64 .x20
  output : out.readReg64 .x19 = s.readReg64 .x19
  stack : out.sp = s.sp
  status : out.status = s.status
  mem : out.mem = s.mem
  pc : out.pc = s.pc + 12#64

theorem setup_effect (s : State) : SetupView s (runDecoded setupCode s) := by
  constructor <;> simp (config := {decide := true}) [setupCode, runDecoded,
    execInstWithSvc, execLogicalImm, evalLogical, execAddSubImm, execMoveWide, evalAddSub,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
    RegFile.read, RegFile.write, BitVec.add_assoc, addWithCarry64_add]
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  simp only [← BitVec.getLsbD_eq_getElem]
  have helper (b : Bool) : BitVec.setWidth 64 (BitVec.ofBool b) = if b then 1#64 else 0#64 := by
    cases b <;> decide +kernel
  exact helper _

#print axioms setup_code
#print axioms setup_effect
end Crypto.BlsG1Mul.ARM64
