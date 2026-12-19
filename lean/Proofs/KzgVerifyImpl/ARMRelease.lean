import Proofs.KzgVerifyImpl.ARMRestore

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.VerifyImpl.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (frameReturnEvents)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.Poly1305.ARM64 (releaseLocals release_locals run_append addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)

open Crypto.Baseline (Address)

theorem finish_checked : Crypto.Poly1305.ARM64.checkStraightLine program 688 finish = true := by
  decide +kernel

def returnEvents (pc sp link : Address) : List InstructionObservation :=
  frameReturnEvents pc sp 96#64 link

theorem release_linked {base : Address} {a s : State} {fast : Bool} (h : Stages.Exit fast a s)
    (pc : s.pc = base + BitVec.ofNat 64 688)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (returnEvents s.pc s.sp (a.readReg64 .lr))
      (returned s) := by
  have u := h.unwind
  have live : (returned s).status = .Running := by rw [Crypto.Kzg.VerifyImpl.ARM64.release_frame];exact u.live
  have trace : decodedEvents finish s = returnEvents s.pc s.sp (a.readReg64 .lr) := u.events
  obtain ⟨ev,run⟩ := fragment_replay finish_checked pc loaded live
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted finish_checked)
  rw [replay_observes run,trace] at linked
  exact linked

#print axioms finish_checked
#print axioms release_linked

end Crypto.Kzg.VerifyImpl.ARM64
