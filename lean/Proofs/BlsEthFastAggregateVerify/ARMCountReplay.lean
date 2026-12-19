import Proofs.BlsEthFastAggregateVerify.ARMHeaderReplay
import Proofs.BlsEthFastAggregateVerify.ARMCount
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsEthFastAggregateVerify.ARM64.Wrapper

open Crypto.Baseline (Address)
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

theorem count_linked {base : Address} (s : State) (pc : s.pc = base + 52#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (h : s.mem.canRead (s.readReg64 .x0+16#64) 8 = true) : LinkedExecution (imageAt base) s (countLog s) (inspected s) := by
  have step := count_effect s h
  have observed := count_events s h
  obtain ⟨ev,run⟩ := fragment_replay count_shape pc image (by rw [step];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted count_shape)
  rw [replay_observes run,observed,step] at path
  exact path

#print axioms count_linked

end Crypto.BlsEthFastAggregateVerify.ARM64.Wrapper
