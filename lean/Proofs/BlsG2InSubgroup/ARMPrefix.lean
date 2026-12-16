import Proofs.BlsG2InSubgroup.ARMEntry

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Arm64
open Crypto.ARM64.Imported (dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length)
variable {s t : State}

theorem setup_public (o : Op) (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents (setup o) s = decodedEvents (setup o) t := by
  cases o <;>
    simp (config := {decide := true}) [setup,arg,decodedEvents,instructionObservation,dataAccesses,
      execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.advancePC,RegFile.write,pc,stack]

theorem prefix_public (n : Site) (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    prefixEvents n s = prefixEvents n t := by
  have a := (setup_effect s (op n)).1
  have b := (setup_effect t (op n)).1
  unfold prefixEvents
  rw [setup_public _ pc stack]
  simp (config := {decide := true}) [jump,instructionObservation,dataAccesses,execInstWithSvc,
    State.writeReg64,State.setPC,a.stack,b.stack,stack,a.pc,b.pc,pc,provision_pc]
  <;> cases op n <;> simp [provision,stack,pc]

theorem prefix_length (n : Site) (s : State) :
    (prefixEvents n s).length = (setup (op n)).length + 1 := by
  rw [prefixEvents,List.length_append,decodedEvents_length];rfl

#print axioms prefix_public
end Crypto.BlsG2InSubgroup.ARM64
