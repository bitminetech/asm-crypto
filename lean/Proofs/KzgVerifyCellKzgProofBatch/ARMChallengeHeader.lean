import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeSize

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
open Arrays (Keep)
open Arm64 Crypto.ARM64.Imported

def memory (s : State) :=
  let m1 := s.mem.write64 (s.readReg64 .x24 + 274472#64) (s.mem.read64 (s.sp + 88#64))
  let m2 := m1.write64 (s.readReg64 .x24 + 274480#64) (s.mem.read64 (s.sp))
  let m3 := m2.write64 (s.readReg64 .x24 + 274488#64) (s.readReg64 .x26)
  let m4 := m3.write64 (s.readReg64 .x24 + 274496#64) (m2.read64 (s.sp + 8#64))
  let m5 := m4.write64 (s.readReg64 .x24 + 274504#64) (s.readReg64 .x21)
  let m6 := m5.write64 (s.readReg64 .x24 + 274512#64) (s.readReg64 .x22)
  let m7 := m6.write64 (s.readReg64 .x24 + 274520#64) (s.readReg64 .x23)
  m7

def Grants (s : State) :=
  s.spAligned = true ∧ s.mem.canRead (s.sp + 88#64) 8 = true ∧
  s.mem.canRead s.sp 8 = true ∧ s.mem.canRead (s.sp + 8#64) 8 = true ∧
  s.mem.canWrite (s.readReg64 .x24 + 274472#64) 8 = true ∧
  s.mem.canWrite (s.readReg64 .x24 + 274480#64) 8 = true ∧
  s.mem.canWrite (s.readReg64 .x24 + 274488#64) 8 = true ∧
  s.mem.canWrite (s.readReg64 .x24 + 274496#64) 8 = true ∧
  s.mem.canWrite (s.readReg64 .x24 + 274504#64) 8 = true ∧
  s.mem.canWrite (s.readReg64 .x24 + 274512#64) 8 = true ∧
  s.mem.canWrite (s.readReg64 .x24 + 274520#64) 8 = true

theorem header_effect (s : State) (h : Grants s) :
    let t := runDecoded header s
    Keep s t ∧ t.mem = memory s ∧ t.pc = s.pc + 36#64 ∧
    t.readReg64 .x28 = s.readReg64 .x24 + 274472#64 := by
  obtain ⟨align,a,b,c,d,e,f,g,j,k,l⟩ := h
  simp [State.spAligned] at align
  simp [State.readReg64,RegFile.read] at d e f g j k l
  simp (config := {decide := true}) [Keep,header,memory,execStp,execStr,State.setMem,
    Memory.writeSized,State.spAligned,align,a,b,c,d,e,f,g,j,k,l,canWrite_write64,canRead_write64,
    runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

#print axioms header_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
