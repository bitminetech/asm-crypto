import Proofs.KzgVerifyBlobKzgProof.ARMTest

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Wrapper

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage fragment_replay checkStraightLine_permitted)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Crypto.KzgVerifyBlobKzgProof.Image

open Crypto.BlsExpandMessageXmd.ARM64 (load)

open Crypto.Poly1305.ARM64 (addImm)

def argsOps : Phase → List Instr
  | .commitment => [addImm .x25 .x23 8,.addSubImm .W64 .ADD .x26 .x25 32 true,
      addImm .x0 .x21 0, addImm .x1 .x26 0]
  | .parse => [move .x2 .x25, move .x0 .x20, .adr false .x1 (BitVec.ofInt 64 (arm64CountDelta - 104))]
  | .proof => [addImm .x0 .x22 0, addImm .x1 .x26 144]
  | .verify => [.addSubImm .W64 .ADD .x0 .x19 288 true, addImm .x0 .x0 288,
      move .x1 .x26, move .x2 .x24]

def arguments (c : Phase) (s : State) : State := match c with
  | .commitment =>
      ((((s.writeReg64 .x25 (s.readReg64 .x23 + 8)).writeReg64 .x26 (s.readReg64 .x23 + 131080)).writeReg64
        .x0 (s.readReg64 .x21)).writeReg64 .x1 (s.readReg64 .x23 + 131080)).setPC (s.pc+16)
  | .parse =>
      (((s.writeReg64 .x2 (s.readReg64 .x25)).writeReg64 .x0 (s.readReg64 .x20)).writeReg64
        .x1 (s.pc+7360)).setPC (s.pc+12)
  | .proof =>
      ((s.writeReg64 .x0 (s.readReg64 .x22)).writeReg64 .x1 (s.readReg64 .x26 + 144)).setPC (s.pc+8)
  | .verify =>
      (((s.writeReg64 .x0 (s.readReg64 .x19 + 1179936)).writeReg64 .x1 (s.readReg64 .x26)).writeReg64 .x2 (s.readReg64 .x24)).setPC (s.pc+16)

theorem args_effect (c : Phase) (s : State) : runDecoded (argsOps c) s = arguments c s := by
  cases c <;> simp (config := {decide := true}) [argsOps,arm64CountDelta,arguments,runDecoded,addImm,move,
    execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,
    shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,State.setPC,BitVec.add_assoc]
  all_goals funext r
  all_goals by_cases h : r = 0#5 <;> simp [h]

def argsLog (c : Phase) (s : State) := observations s.pc s.sp
  (s.pc + BitVec.ofNat 64 (callPC c - argPC c)) (List.replicate ((argsOps c).length-1) [])

theorem args_events (c : Phase) (s : State) : decodedEvents (argsOps c) s = argsLog c s := by
  cases c <;> simp (config := {decide := true}) [argsOps,argsLog,arm64CountDelta,observations,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,addImm,move,execAddSubImm,evalAddSub,execLogicalShift,evalLogical,
    State.writeReg,State.writeReg64,State.advancePC,BitVec.add_assoc,callPC,argPC,List.replicate]

theorem args_checked (c : Phase) :
    checkStraightLine (routineImage arm64Instructions) (argPC c) (argsOps c) = true := by
  cases c <;> decide +kernel

theorem args_linked {base : BitVec 64} (c : Phase) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (argPC c)) (live : s.status = .Running)
    (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (argsLog c s) (arguments c s) := by
  obtain ⟨ev,run⟩ := fragment_replay (args_checked c) pc image (by rw [args_effect]; cases c <;> exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted (args_checked c))
  rw [replay_observes run,args_events,args_effect] at path
  exact path

#print axioms args_effect
#print axioms args_events
#print axioms args_checked
#print axioms args_linked

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Wrapper
