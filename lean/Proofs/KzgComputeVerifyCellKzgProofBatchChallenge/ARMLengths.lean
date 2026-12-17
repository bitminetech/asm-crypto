import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCapacity

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported

private theorem zero_eq (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = (x == y) := by
  change ((AddWithCarry64 x (~~~y) true).1 == 0#64) = _
  rw [addWithCarry64_sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    calc x = (x - y) + y := (BitVec.sub_add_cancel x y).symm
      _ = y := by rw [h, BitVec.zero_add]
  · rintro rfl
    exact BitVec.sub_self _

def lengthState (s : State) (value : BitVec 64) (bad : BitVec 64) :=
  ((s.writeReg64 .x9 value).setPState (AddWithCarry64 value (~~~s.readReg64 .x27) true).2).setPC
    (s.pc + if value = s.readReg64 .x27 then 12#64 else bad)

theorem matchA_effect (s : State) (read : s.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true) :
    runDecoded ((sizeA.drop 1) ++ matchA) s =
      lengthState s (s.mem.read64 (s.readReg64 .x21 + 16#64)) 404#64 := by
  rw [sizeA_bytes,matchA_bytes]
  change s.mem.canRead (s.regs.regs 21#5 + 16#64) 8 = true at read
  simp (config := {decide := true}) [sizeAOps,matchAOps,lengthState,runDecoded,execInstWithSvc,
    execAddSubShift,evalAddSub,zero_eq,shiftVal,shift64,execLdr,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,read,Reg.x21,Reg.x9,Reg.x27]
  split <;> simp_all

theorem matchB_effect (s : State) (read : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true) :
    runDecoded (sizeB ++ matchB) s =
      lengthState s (s.mem.read64 (s.readReg64 .x22 + 16#64)) 392#64 := by
  rw [sizeB_bytes,matchB_bytes]
  change s.mem.canRead (s.regs.regs 22#5 + 16#64) 8 = true at read
  simp (config := {decide := true}) [sizeBOps,matchBOps,lengthState,runDecoded,execInstWithSvc,
    execAddSubShift,evalAddSub,zero_eq,shiftVal,shift64,execLdr,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,read,Reg.x22,Reg.x9,Reg.x27]
  split <;> simp_all

theorem matchC_effect (s : State) (read : s.mem.canRead (s.readReg64 .x23 + 16#64) 8 = true) :
    runDecoded (sizeC ++ matchC) s =
      lengthState s (s.mem.read64 (s.readReg64 .x23 + 16#64)) 380#64 := by
  rw [sizeC_bytes,matchC_bytes]
  change s.mem.canRead (s.regs.regs 23#5 + 16#64) 8 = true at read
  simp (config := {decide := true}) [sizeCOps,matchCOps,lengthState,runDecoded,execInstWithSvc,
    execAddSubShift,evalAddSub,zero_eq,shiftVal,shift64,execLdr,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,read,Reg.x23,Reg.x9,Reg.x27]
  split <;> simp_all

#print axioms matchA_effect
#print axioms matchB_effect
#print axioms matchC_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
