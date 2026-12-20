import Proofs.BlsExpandMessageXmd.ARMEvents
import Proofs.KzgVerifyKzgProof.ARMPrologue

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Wrapper

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage fragment_replay checkStraightLine_permitted)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Crypto.KzgVerifyKzgProof.Image

def moves := [move .x19 .x0, move .x20 .x1, move .x21 .x2, move .x22 .x3,
  move .x23 .x4, move .x24 .x5, move .x25 .x6]

theorem moves_checked : checkStraightLine (routineImage arm64Instructions) 28 moves = true := by
  decide +kernel

def moved (s : State) :=
  (((((((s.writeReg64 .x19 (s.readReg64 .x0)).writeReg64 .x20 (s.readReg64 .x1)).writeReg64
    .x21 (s.readReg64 .x2)).writeReg64 .x22 (s.readReg64 .x3)).writeReg64
    .x23 (s.readReg64 .x4)).writeReg64 .x24 (s.readReg64 .x5)).writeReg64 .x25 (s.readReg64 .x6)).setPC (s.pc+28#64)

theorem moves_effect (s : State) : runDecoded moves s = moved s := by
  simp (config := {decide := true}) [moves,move,runDecoded,moved,execInstWithSvc,execLogicalShift,
    evalLogical,shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,State.setPC,BitVec.add_assoc]

def moveLog (s : State) := observations s.pc s.sp (s.pc+28#64) [[],[],[],[],[],[]]

theorem moves_events (s : State) : decodedEvents moves s = moveLog s := by
  simp (config := {decide := true}) [moves,move,decodedEvents,moveLog,observations,instructionObservation,
    dataAccesses,execInstWithSvc,execLogicalShift,State.writeReg,State.writeReg64,State.advancePC,
    evalLogical,BitVec.add_assoc]

theorem moves_linked {base : BitVec 64} (s : State) (pc : s.pc = base + 28#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (moveLog s) (moved s) := by
  obtain ⟨ev,run⟩ := fragment_replay moves_checked pc image (by rw [moves_effect]; exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted moves_checked)
  rw [replay_observes run,moves_events,moves_effect] at path
  exact path

#print axioms moves_checked
#print axioms moves_effect
#print axioms moves_events
#print axioms moves_linked

end Crypto.Kzg.VerifyKzgProof.ARM64.Wrapper
