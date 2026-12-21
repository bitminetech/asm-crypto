import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeSetup

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
open Arrays (Keep)
open Arm64 Crypto.ARM64.Imported

def extent (s : State) :=
  CellChallenge.scratchWord (s.mem.read64 (s.readReg64 .x0))
    (s.mem.read64 (s.readReg64 .x0 + 16#64))

theorem size_effect (s : State)
    (first : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (third : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true)
    (grant : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    let t := runDecoded size s
    Keep s t ∧ t.mem = s.mem.write64 (s.readReg64 .x1) (extent s) ∧
    t.pc = s.pc + 32#64 ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .x2 = s.readReg64 .x2 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at first third grant
  simp (config := {decide := true}) [size,Keep,extent,CellChallenge.scratchWord,
    execDataProc3,execMoveWide,execStr,Memory.writeSized,State.setMem,
    first,third,grant,Reg.x0,Reg.x1,Reg.x9,Reg.x10,Reg.x11,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

#print axioms size_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
