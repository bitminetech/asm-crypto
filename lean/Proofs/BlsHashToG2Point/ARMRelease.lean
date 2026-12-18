import Proofs.BlsHashToG2Point.ARMChecked

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Wrapper

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (frameReturnEvents)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

theorem release {base : Address} {a s : State} (h : Returned a s)
    (pc : s.pc = base + 220#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (frameReturnEvents s.pc s.sp 96#64 (a.readReg64 .lr))
      (returned s) := by
  obtain ⟨ev,run⟩ := fragment_replay finish_checked pc loaded h.live
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted finish_checked)
  rw [replay_observes run,h.events] at linked
  exact linked

#print axioms release

end Crypto.BlsHashToG2Point.ARM64.Wrapper
