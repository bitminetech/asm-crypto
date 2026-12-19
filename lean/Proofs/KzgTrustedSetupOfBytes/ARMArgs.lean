import Proofs.KzgTrustedSetupOfBytes.ARMBump

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Wrapper

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage fragment_replay checkStraightLine_permitted)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Crypto.KzgTrustedSetupOfBytes.Image

open Crypto.BlsExpandMessageXmd.ARM64 (load)
def argsPC : Series → Nat
  | .lagrange => 108
  | .monomial => 160
  | .second => 212


def argsOps (c : Series) : List Instr :=
  [.moveWide .W64 .MOVZ .x10 (BitVec.ofNat 16 c.stride) 0,
   match c with
   | .lagrange => .dataProc3 .W64 .MADD .x1 .x9 .x10 .x22
   | _ => .dataProc3 .W64 .MADD .x1 .x24 .x10 .x25,
   .moveWide .W64 .MOVZ .x10 (BitVec.ofNat 16 c.width) 0,
   .dataProc3 .W64 .MADD .x0 .x24 .x10 .x23]

theorem args_checked (c : Series) :
    checkStraightLine (routineImage arm64Instructions) (argsPC c) (argsOps c) = true := by
  cases c <;> decide +kernel

def destination (c : Series) (s : State) :=
  (match c with | .lagrange => s.readReg64 .x22 | _ => s.readReg64 .x25) +
    (match c with | .lagrange => s.readReg64 .x9 | _ => s.readReg64 .x24) * BitVec.ofNat 64 c.stride

def arguments (c : Series) (s : State) :=
  let t := (s.writeReg64 .x10 (BitVec.ofNat 64 c.stride)).writeReg64 .x1 (destination c s)
  let u := t.writeReg64 .x10 (BitVec.ofNat 64 c.width)
  (u.writeReg64 .x0 (s.readReg64 .x23 + s.readReg64 .x24 * BitVec.ofNat 64 c.width)).setPC (s.pc+16)

theorem args_effect (c : Series) (s : State) : runDecoded (argsOps c) s = arguments c s := by
  cases c <;> simp (config := {decide := true}) [argsOps,arguments,destination,Series.stride,Series.width,
    runDecoded,execInstWithSvc,execMoveWide,execDataProc3,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.setPC,BitVec.add_assoc]

def argsLog (s : State) := observations s.pc s.sp (s.pc+16) [[],[],[]]

theorem args_events (c : Series) (s : State) : decodedEvents (argsOps c) s = argsLog s := by
  cases c <;> simp (config := {decide := true}) [argsOps,argsLog,observations,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,execMoveWide,execDataProc3,
    State.writeReg,State.writeReg64,State.advancePC,BitVec.add_assoc]

theorem args_linked {base : BitVec 64} (c : Series) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (argsPC c)) (live : s.status = .Running)
    (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (argsLog s) (arguments c s) := by
  obtain ⟨ev,run⟩ := fragment_replay (args_checked c) pc image (by rw [args_effect]; exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted (args_checked c))
  rw [replay_observes run,args_events,args_effect] at path
  exact path

#print axioms args_checked
#print axioms args_effect
#print axioms args_events
#print axioms args_linked

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Wrapper
