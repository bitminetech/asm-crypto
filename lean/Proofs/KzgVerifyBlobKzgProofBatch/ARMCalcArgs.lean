import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcOps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


def Granted (eval : Bool) (s : State) :=
  ((s.sp &&& 15#64) == 0#64) = true ∧ s.mem.canRead (s.sp+16#64) 8 = true ∧
    (eval = true → s.mem.canRead (s.sp+24#64) 8 = true)

def arg0 (eval : Bool) (s : State) :=
  if eval then s.mem.read64 (s.sp+16#64) + (s.readReg64 .x26 <<< 5)
  else s.readReg64 .x20 + (s.readReg64 .x26 <<< 17)

def arg1 (eval : Bool) (s : State) :=
  if eval then s.readReg64 .x23 else s.readReg64 .x26 * 48#64 + s.readReg64 .x21

def arg2 (s : State) := s.readReg64 .x23 + 131072#64
def arg3 (eval : Bool) (s : State) :=
  s.mem.read64 (s.sp + if eval then 24#64 else 16#64) + (s.readReg64 .x26 <<< 5)

theorem effect (eval : Bool) (s : State) (access : Granted eval s) :
    let t := runDecoded (headOps eval) s
    t.readReg64 .x0 = arg0 eval s ∧ t.readReg64 .x1 = arg1 eval s ∧
    t.readReg64 .x2 = arg2 s ∧ t.readReg64 .x3 = arg3 eval s ∧
    t.pc = s.pc + 24#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  obtain ⟨align,first,second⟩ := access
  have aligned := beq_iff_eq.mp align
  cases eval <;> simp (config := {decide := true}) [runDecoded,headOps,indexed,move,arg0,arg1,arg2,arg3,
    execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,
    evalLogical,shiftVal,shift64,execDataProc3,execMoveWide,execLdr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,BitVec.add_assoc,aligned,first] at second ⊢
  all_goals simp [second,first,aligned,BitVec.mul_comm,BitVec.add_comm]
  all_goals bv_omega

def Literal (eval : Bool) (s : State) :=
  eval = false → s.mem.canRead (s.pc + 18200#64) 8 = true ∧ s.mem.read64 (s.pc + 18200#64) = 131240#64

def sized (eval : Bool) (s : State) := (s.writeReg64 .x9 (capacity eval)).setPC (s.pc + 4#64)

theorem amount_effect (eval : Bool) (s : State) (h : Literal eval s) :
    execInstWithSvc noSyscalls (amount eval) s = sized eval s := by
  cases eval
  · obtain ⟨read,value⟩ := h rfl
    simp (config := {decide := true}) [amount,sized,capacity,execInstWithSvc,execLdrLit,
      MemWidth.bytes,Memory.readSized,read,value,State.writeReg,State.advancePC]
    rfl
  · rfl

#print axioms effect
#print axioms amount_effect

end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
