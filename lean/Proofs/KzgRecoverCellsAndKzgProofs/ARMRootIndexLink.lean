import Proofs.KzgRecoverCellsAndKzgProofs.ARMDescendSafe
import Proofs.KzgBitReversal.ARM64BitOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.RootIndex
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)
open Blocks (Context Installed Path)

def reverseOps : List Instr :=
  [.dataProc1 .W64 .RBIT .x9 .x9,.bitfield .W64 .UBFM .x9 .x9 57 63]

theorem reverse_checked : checkStraightLine (Calls.program .recover) 476 reverseOps = true := by
  decide +kernel

def reversedState (s : State) :=
  let t := s.writeReg64 .x9 (s.readReg64 .x9).reverse
  (t.writeReg64 .x9 ((s.readReg64 .x9).reverse >>> (57 : Nat))).setPC (s.pc+8)

theorem reverse_effect (s : State) : runDecoded reverseOps s = reversedState s := by
  have rev := Crypto.KzgBitReversal.ARM64.reverseBits_eq_reverse (s.readReg64 .x9)
  unfold reversedState
  rw [← rev]
  let u := s.writeReg64 .x9 (reverseBits (s.readReg64 .x9))
  change (u.writeReg64 .x9 (reverseBits (s.readReg64 .x9) >>> (57 : Nat))).setPC (s.pc+4+4) = _
  rw [BitVec.add_assoc]
  rfl

theorem reverse_value {s : State} {i : Nat} (lt : i < 128) (eq : s.readReg64 .x9 = BitVec.ofNat 64 i) :
    (reversedState s).readReg64 .x9 = BitVec.ofNat 64 (Short.reverse i) := by
  change (s.readReg64 .x9).reverse >>> (57 : Nat) = _
  rw [eq,Short.arm lt]

def reverseLog (s : State) := observations s.pc s.sp (s.pc+8) [[]]

theorem reverse_events (s : State) : decodedEvents reverseOps s = reverseLog s := by
  simp (config := {decide := true}) [reverseOps,reverseLog,observations,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,execDataProc1,execBitfield,
    State.writeReg,State.writeReg64,State.advancePC,BitVec.add_assoc]


theorem reverse_linked {c : Context} (s : State) (pc : s.pc = c.base + 476#64)
    (live : s.status = .Running) (image : Installed c s) :
    Path c s (reverseLog s) (reversedState s) := by
  have path := Placed.sequence (instructions := reverseOps) (start := 476)
    reverse_checked pc image (by rw [reverse_effect];exact live)
  rw [reverse_events,reverse_effect] at path
  exact path

#print axioms reverse_checked
#print axioms reverse_effect
#print axioms reverse_value
#print axioms reverse_events
#print axioms reverse_linked
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.RootIndex
