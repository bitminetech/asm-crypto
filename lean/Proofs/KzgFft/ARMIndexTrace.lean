import Proofs.KzgFft.ARMWritePath

set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : State}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

theorem index_trace (h : Running c s) {d : Context} (k : Running d t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents indices s = decodedEvents indices t ∧ (decodedEvents indices s).length ≤ 24 := by
  simp (config := {decide := true}) [indices_bytes,indicesOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    execDataProc2,execDataProc3,execMoveWide,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.setPC,State.advancePC,RegFile.read,RegFile.write]

theorem direction_trace (h : Running c s) {d : Context} (k : Running d t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (inv : c.req.inverse = d.req.inverse) :
    decodedEvents direction s = decodedEvents direction t ∧ (decodedEvents direction s).length ≤ 2 := by
  have hs := h.regs.flag
  have ht := k.regs.flag
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at hs ht
  simp (config := {decide := true}) [direction_bytes,directionOps,pc,hs,ht,inv,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,State.readReg,State.readReg64,State.setPC,
    State.advancePC,RegFile.read,sp] <;> split_ifs <;> simp

theorem invert_trace (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents invertIndex s = decodedEvents invertIndex t ∧ (decodedEvents invertIndex s).length ≤ 5 := by
  simp (config := {decide := true}) [invertIndex_bytes,invertIndexOps,pc,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,sp,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,RegFile.read,RegFile.write]

#print axioms index_trace
end Crypto.Kzg.Fft.ARM64
