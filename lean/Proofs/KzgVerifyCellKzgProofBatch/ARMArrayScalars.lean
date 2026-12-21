import Proofs.KzgVerifyCellKzgProofBatch.ARMArrayPoints

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Arrays

open Arm64 Crypto.ARM64.Imported

def scalarMemory (s : State) :=
  let m1 := s.mem.write64 (s.sp + 40#64) (s.readReg64 .x9 + (s.readReg64 .x26 <<< 11))
  let m2 := m1.write64 (s.sp + 48#64) (s.readReg64 .x9 + (s.readReg64 .x26 <<< 11) + s.readReg64 .x11)
  let m3 := m2.write64 (s.sp + 56#64) (s.readReg64 .x9 + (s.readReg64 .x26 <<< 11) + s.readReg64 .x11 + s.readReg64 .x11)
  let m4 := m3.write64 (s.sp + 64#64) (s.readReg64 .x9 + (s.readReg64 .x26 <<< 11) + s.readReg64 .x11 + s.readReg64 .x11 + s.readReg64 .x11)
  let m5 := m4.write64 (s.sp + 72#64) (s.readReg64 .x9 + (s.readReg64 .x26 <<< 11) + s.readReg64 .x11 + s.readReg64 .x11 + s.readReg64 .x11 + s.readReg64 .x11)
  m5

theorem scalars_effect (s : State) (write : Writable s) :
    let t := runDecoded scalars s
    Keep s t ∧ t.mem = scalarMemory s ∧ t.pc = s.pc + 40#64 ∧
    t.readReg64 .x9 = s.readReg64 .x9 + (s.readReg64 .x26 <<< 11) + s.readReg64 .x11 + s.readReg64 .x11 + s.readReg64 .x11 + s.readReg64 .x11 := by
  obtain ⟨align,rights⟩ := write
  simp [State.spAligned] at align
  have w5 : s.mem.canWrite (s.sp + 40#64) 8 = true := rights 5
  have w6 : s.mem.canWrite (s.sp + 48#64) 8 = true := rights 6
  have w7 : s.mem.canWrite (s.sp + 56#64) 8 = true := rights 7
  have w8 : s.mem.canWrite (s.sp + 64#64) 8 = true := rights 8
  have w9 : s.mem.canWrite (s.sp + 72#64) 8 = true := rights 9
  simp (config := {decide := true}) [Keep,scalars,store,advance,scalarMemory,runDecoded,execInstWithSvc,
    execStr,execAddSubShift,evalAddSub,addWithCarry64_add,shiftVal,shift64,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setMem,
    RegFile.read,RegFile.write,State.advancePC,State.spAligned,align,canWrite_write64,
    w5,w6,w7,w8,w9,BitVec.add_assoc]

#print axioms scalars_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Arrays
