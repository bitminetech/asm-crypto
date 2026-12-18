import Proofs.BlsAggregate.ARMGate
import Proofs.BlsAggregate.ARMLaunch
namespace Crypto.BlsAggregate.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Arm64
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm call_state)
open Crypto.X25519.Mul.ARM64 (mov)

theorem gate_events (s : State) :
    decodedEvents gate s = [⟨s.pc,s.pc + (if s.readReg64 .x0 = 0#64 then 4#64 else 72#64),
      s.sp,s.sp,[]⟩] := by
  have step := parse_step s
  unfold Crypto.ChaCha20.ARM64.execute at step
  rw [show gate = [parseGate] from gate_bytes]
  simp only [decodedEvents,instructionObservation,step,State.setPC]
  rfl

theorem parse_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    parseTrace s = parseTrace t ∧ (parseTrace s).length = 3 := by
  simp (config := {decide := true}) [parseTrace,parseArgs_bytes,Child.events,callAt,runDecoded,
    decodedEvents,instructionObservation,dataAccesses,mov,addImm,execInstWithSvc,execLogicalShift,
    evalLogical,execAddSubImm,evalAddSub,State.readReg,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,pc,sp]

theorem add_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    addTrace s = addTrace t ∧ (addTrace s).length = 4 := by
  simp (config := {decide := true}) [addTrace,addArgs_bytes,Child.events,callAt,runDecoded,
    decodedEvents,instructionObservation,dataAccesses,addImm,execInstWithSvc,
    execAddSubImm,evalAddSub,State.readReg,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,pc,sp]

theorem compress_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    compressTrace s = compressTrace t ∧ (compressTrace s).length = 3 := by
  simp (config := {decide := true}) [compressTrace,compressArgs_bytes,Child.events,callAt,runDecoded,
    decodedEvents,instructionObservation,dataAccesses,addImm,execInstWithSvc,
    execAddSubImm,evalAddSub,State.readReg,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,pc,sp]

#print axioms gate_events
#print axioms parse_public
#print axioms add_public
#print axioms compress_public

end Crypto.BlsAggregate.ARM64
