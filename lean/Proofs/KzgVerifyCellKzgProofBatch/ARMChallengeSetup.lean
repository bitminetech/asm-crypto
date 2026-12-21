import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeOps
import Proofs.KzgVerifyCellKzgProofBatch.TranscriptPrepared

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
open Arrays (Keep)
open Arm64 Crypto.ARM64.Imported

theorem setup_effect (s : State)
    (align : s.spAligned = true) (grant : s.mem.canRead (s.sp + 72#64) 8 = true) :
    let t := runDecoded setup s
    Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 16#64 ∧
    t.readReg64 .x0 = s.readReg64 .x28 ∧
    t.readReg64 .x1 = s.mem.read64 (s.sp + 72#64) ∧
    t.readReg64 .x2 = s.readReg64 .x24 + 262144#64 := by
  simp [State.spAligned] at align
  simp (config := {decide := true}) [setup,Keep,execLogicalShift,evalLogical,shiftVal,shift64,
    State.spAligned,align,grant,
    runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

#print axioms setup_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
