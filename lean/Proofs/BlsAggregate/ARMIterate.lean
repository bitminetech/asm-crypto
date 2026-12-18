import Proofs.BlsAggregate.ARMGate
import Proofs.BlsAggregate.ARMArgs
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsAggregate.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)


open Crypto.ARM64.Imported (addWithCarry64_sub)

def advance : List Instr := [addImm .x21 .x21 96, .addSubImm .W64 .SUBS .x22 .x22 1 false]

theorem iterate_bytes : iterate = advance ++ [.bCond .NE (-52#64)] := by decide +kernel

theorem advance_effect (s : State) :
    let t := runDecoded advance s
    t.readReg64 .x21 = s.readReg64 .x21 + 96#64 ∧
    t.readReg64 .x22 = s.readReg64 .x22 - 1#64 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧ t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = s.pc + 8#64 ∧ t.status = s.status ∧
    t.pstate.z = (s.readReg64 .x22 - 1#64 == 0#64) := by
  simp (config := {decide := true}) [advance,addImm,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,State.setPState,RegFile.read,
    RegFile.write,addWithCarry64_add,BitVec.add_assoc]
  simp [AddWithCarry64,BitVec.truncate_eq_setWidth,BitVec.setWidth_add]
  bv_kernel

theorem back_edge (s : State) (d : BitVec 64) :
    runDecoded [.bCond .NE d] s =
    s.setPC (s.pc + if s.pstate.z then 4#64 else d) := by
  cases h : s.pstate.z <;> simp [runDecoded,execInstWithSvc,ConditionHolds,h,State.advancePC,State.setPC]

theorem iterate_effect (s : State) :
    let t := runDecoded iterate s
    t.readReg64 .x21 = s.readReg64 .x21 + 96#64 ∧
    t.readReg64 .x22 = s.readReg64 .x22 - 1#64 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧ t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.pc = s.pc + if s.readReg64 .x22 - 1#64 = 0#64 then 12#64 else -44#64 := by
  obtain ⟨a,b,c,l,rgt,d,e,f,g,z⟩ := advance_effect s
  rw [iterate_bytes,Crypto.Poly1305.ARM64.run_append,back_edge]
  refine ⟨a,b,c,l,rgt,d,e,g,?_⟩
  simp only [State.setPC,f,z,beq_iff_eq]
  split <;> rw [BitVec.add_assoc] <;> rfl

#print axioms iterate_bytes
#print axioms advance_effect
#print axioms back_edge
#print axioms iterate_effect

end Crypto.BlsAggregate.ARM64
