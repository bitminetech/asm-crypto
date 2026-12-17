import Proofs.KzgG1Fft.ARMCalls
import Proofs.KzgG1Fft.ARMCopyWord
import Proofs.KzgG1Fft.ARMIndices

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
variable {s t : Arm64.State}

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def prepared (k : Site) (s : State) := runDecoded (arguments k) s

def callEvents (k : Site) (s : State) :=
  decodedEvents (arguments k) s ++ [instructionObservation (callAt (site k) (delta k)) (prepared k s)]

theorem call_public (k : Site) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    callEvents k s = callEvents k t ∧ (callEvents k s).length ≤ 7 := by
  rw [callEvents,callEvents]
  cases k <;> simp (config := {decide := true}) [arguments,productArgs_bytes,productArgsOps,diffArgs_bytes,diffArgsOps,sumArgs_bytes,sumArgsOps,negArgs_bytes,negArgsOps,prepared,callAt,runDecoded,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execMoveWide,execDataProc3,execAddSubImm,evalAddSub,
    execAddSubShift,execLogicalShift,evalLogical,State.readReg,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,pc,sp]

end Crypto.Kzg.G1Fft.ARM64
