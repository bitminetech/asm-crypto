import Proofs.KzgVerifyCellKzgProofBatch.ARMArrayStrides

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Arrays

open Arm64 Crypto.ARM64.Imported

def Writable (s : State) :=
  s.spAligned = true ∧
  ∀ i : Fin 12, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true

def pointMemory (s : State) :=
  let m1 := s.mem.write64 (s.sp + 0#64) (s.readReg64 .x9)
  let m2 := m1.write64 (s.sp + 8#64) (s.readReg64 .x9 + s.readReg64 .x10)
  let m3 := m2.write64 (s.sp + 16#64) (s.readReg64 .x9 + s.readReg64 .x10 + s.readReg64 .x10)
  let m4 := m3.write64 (s.sp + 24#64) (s.readReg64 .x9 + s.readReg64 .x10 + s.readReg64 .x10 + s.readReg64 .x12)
  let m5 := m4.write64 (s.sp + 32#64) (s.readReg64 .x9 + s.readReg64 .x10 + s.readReg64 .x10 + s.readReg64 .x12 + s.readReg64 .x12)
  m5

theorem points_effect (s : State) (write : Writable s) :
    let t := runDecoded points s
    Keep s t ∧ t.mem = pointMemory s ∧ t.pc = s.pc + 36#64 ∧
    t.readReg64 .x11 = s.readReg64 .x11 ∧
    t.readReg64 .x9 = s.readReg64 .x9 + s.readReg64 .x10 + s.readReg64 .x10 + s.readReg64 .x12 + s.readReg64 .x12 := by
  obtain ⟨align,rights⟩ := write
  simp [State.spAligned] at align
  have a : s.mem.canWrite s.sp 8 = true := by simpa using rights 0
  have w1 : s.mem.canWrite (s.sp + 8#64) 8 = true := rights 1
  have w2 : s.mem.canWrite (s.sp + 16#64) 8 = true := rights 2
  have w3 : s.mem.canWrite (s.sp + 24#64) 8 = true := rights 3
  have w4 : s.mem.canWrite (s.sp + 32#64) 8 = true := rights 4
  simp (config := {decide := true}) [Keep,points,store,advance,pointMemory,runDecoded,execInstWithSvc,
    execStr,execAddSubShift,evalAddSub,addWithCarry64_add,shiftVal,shift64,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setMem,
    RegFile.read,RegFile.write,State.advancePC,State.spAligned,align,canWrite_write64,
    a,w1,w2,w3,w4,BitVec.add_assoc]

#print axioms points_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Arrays
