import Proofs.KzgEvaluate.ARMPrelude
import Proofs.KzgEvaluate.Difference

namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.ARM64.Imported
open Arm64
open Crypto.P256.ModAdd.ARM64 (ReadBlock)
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def rootAddr (s : State) := s.readReg64 .x22 + (s.readReg64 .x25 <<< 5)
def unequalBits (s : State) := differences s.mem (rootAddr s) (s.readReg64 .x21)
def inspected (s : State) := runDecoded compare s

private theorem zero_flag (w : BitVec 64) :
    (AddWithCarry64 w 18446744073709551615#64 true).2.z = (w == 0#64) := by
  have same : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 w)) = w := by
    bv_kernel
  simp [AddWithCarry64,same]

theorem inspect_data (s : State) (r : ReadBlock s.mem (rootAddr s))
    (z : ReadBlock s.mem (s.readReg64 .x21)) :
    let u := inspected s
    u.readReg64 .x19 = s.readReg64 .x19 ∧
    u.readReg64 .x20 = s.readReg64 .x20 ∧
    u.readReg64 .x21 = s.readReg64 .x21 ∧
    u.readReg64 .x22 = s.readReg64 .x22 ∧
    u.readReg64 .x23 = s.readReg64 .x23 ∧
    u.readReg64 .x24 = s.readReg64 .x24 ∧
    u.readReg64 .x25 = s.readReg64 .x25 ∧
    u.mem = s.mem ∧ u.sp = s.sp ∧ u.status = s.status ∧
      u.pc = s.pc + if unequalBits s = 0#64 then 72#64 else 104#64 := by
  obtain ⟨a,b,c,d⟩ := r
  obtain ⟨e,f,g,h⟩ := z
  rw [inspected,compare_bytes]
  simp (config := {decide := true}) [rootAddr,State.readReg64,RegFile.read,BitVec.add_assoc] at a b c d e f g h
  by_cases flag : unequalBits s = 0#64 <;>
    simp (config := {decide := true}) [-BitVec.or_eq_zero_iff,unequalBits,differences,rootAddr,State.readReg64,RegFile.read,BitVec.add_assoc] at flag <;>
    simp (config := {decide := true, maxSteps := 500000}) [-BitVec.or_eq_zero_iff,flag,compareOps,unequalBits,differences,rootAddr,execMoveWide,
    execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,runDecoded,execInstWithSvc,execLdp,checkAddrSPAligned,AddrMode.baseReg,
    checkRegSPAligned,evalAddrMode,Memory.readSized,MemWidth.bytes,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,State.setPC,State.advancePC,RegFile.read,RegFile.write,
    State.setPState,ConditionHolds,zero_flag,BitVec.add_assoc,a,b,c,d,e,f,g,h]

end Crypto.Kzg.Evaluate.ARM64
