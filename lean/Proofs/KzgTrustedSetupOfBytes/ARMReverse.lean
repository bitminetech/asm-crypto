import Proofs.KzgTrustedSetupOfBytes.ARMArgs
import Proofs.KzgBitReversal.ARM64BitOps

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
open Crypto.KzgBitReversal (Index reversed reverseWordLoop appendBit)

def reverseOps : List Instr :=
  [.dataProc1 .W64 .RBIT .x9 .x24,.bitfield .W64 .UBFM .x9 .x9 52 63]

theorem reverse_checked : checkStraightLine (routineImage arm64Instructions) 100 reverseOps = true := by
  decide +kernel

def reversedState (s : State) :=
  let t := s.writeReg64 .x9 (s.readReg64 .x24).reverse
  (t.writeReg64 .x9 ((s.readReg64 .x24).reverse >>> (52 : Nat))).setPC (s.pc+8)

theorem reverse_effect (s : State) : runDecoded reverseOps s = reversedState s := by
  have rev := Crypto.KzgBitReversal.ARM64.reverseBits_eq_reverse (s.readReg64 .x24)
  unfold reversedState
  rw [← rev]
  let u := s.writeReg64 .x9 (reverseBits (s.readReg64 .x24))
  change (u.writeReg64 .x9 (reverseBits (s.readReg64 .x24) >>> (52 : Nat))).setPC (s.pc+4+4) = _
  rw [BitVec.add_assoc]
  rfl

theorem reverse_value {s : State} {i : Index 12} (eq : s.readReg64 .x24 = BitVec.ofNat 64 i.val) :
    (reversedState s).readReg64 .x9 = BitVec.ofNat 64 (reversed 12 i).val := by
  change (s.readReg64 .x24).reverse >>> (52 : Nat) = _
  rw [eq,Series.reverse_native]

def reverseLog (s : State) := observations s.pc s.sp (s.pc+8) [[]]

theorem reverse_events (s : State) : decodedEvents reverseOps s = reverseLog s := by
  simp (config := {decide := true}) [reverseOps,reverseLog,observations,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,execDataProc1,execBitfield,
    State.writeReg,State.writeReg64,State.advancePC,BitVec.add_assoc]

theorem reverse_linked {base : BitVec 64} (s : State) (pc : s.pc = base+100#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (reverseLog s) (reversedState s) := by
  obtain ⟨ev,run⟩ := fragment_replay reverse_checked pc image (by rw [reverse_effect]; exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted reverse_checked)
  rw [replay_observes run,reverse_events,reverse_effect] at path
  exact path

#print axioms reverse_checked
#print axioms reverse_effect
#print axioms reverse_value
#print axioms reverse_events
#print axioms reverse_linked

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Wrapper
