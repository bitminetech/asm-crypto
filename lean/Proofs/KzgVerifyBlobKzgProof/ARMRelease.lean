import Proofs.KzgVerifyBlobKzgProof.Route
import Proofs.KzgVerifyBlobKzgProof.ARMGateReplay
import Proofs.KzgVerifyBlobKzgProof.ARMRestore

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Wrapper

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (frameReturnEvents)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.Poly1305.ARM64 (releaseLocals release_locals run_append addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)

open Crypto.Baseline (Address)

open Crypto.BlsHashToG2Point.ARM64 (finish returned)

def epilogue (short : Route) : Nat := match short with
  | .accepted => 220
  | .tooSmall => 252
  | .commitment => 284
  | .proof => 316

theorem finish_checked (short : Route) : Crypto.Poly1305.ARM64.checkStraightLine program (epilogue short) finish = true := by
  cases short <;> decide +kernel

def returnEvents (pc sp link : Address) : List InstructionObservation :=
  frameReturnEvents pc sp 96#64 link

theorem release (short : Route) {base : Address} {a s : State} {fast : Bool} (h : Stages.Exit fast a s)
    (pc : s.pc = base + BitVec.ofNat 64 (epilogue short))
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (returnEvents s.pc s.sp (a.readReg64 .lr))
      (returned s) := by
  have u := h.unwind
  have live := u.live
  have trace : decodedEvents finish s = returnEvents s.pc s.sp (a.readReg64 .lr) := u.events
  obtain ⟨ev,run⟩ := fragment_replay (finish_checked short) pc loaded live
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted (finish_checked short))
  rw [replay_observes run,trace] at linked
  exact linked

#print axioms finish_checked
#print axioms release

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Wrapper
