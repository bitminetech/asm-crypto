import Proofs.KzgVerifyCellKzgProofBatch.ARMRowLaunch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)

theorem preserved (r : Rows) (s : State) (access : Readable r s) :
    Arrays.Keep s (runDecoded (args r) s) := by
  obtain ⟨align,read⟩ := access
  simp [State.spAligned] at align
  cases r
  case' commitments => obtain ⟨a,b⟩ := read
  all_goals
    simp (config := {decide := true}) [*,args,Arrays.Keep,move,runDecoded,execInstWithSvc,
      execAddSubShift,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,
      execDataProc3,execMoveWide,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg,State.readReg64,
      State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,State.spAligned]

open Crypto.Kzg.BatchImages.CellRoutine.ARM64

theorem entered_keep (s : State) (r : Rows) (base : BitVec 64) :
    Arrays.Keep s (Calls.entered (call r) base s) := by
  simp (config := {decide := true}) [Arrays.Keep,Calls.entered,State.writeReg64,State.readReg64,State.setPC,RegFile.read,RegFile.write]

#print axioms preserved
#print axioms entered_keep
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
