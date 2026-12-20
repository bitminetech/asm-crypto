import Proofs.BlsFastAggregateVerifyCached.ARMHeaderReplay
import Proofs.BlsFastAggregateVerifyCached.ARMSelect

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Wrapper

open Crypto.Baseline (Address)
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

theorem choose_linked {base : Address} (s : State) (pc : s.pc = base + 56#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (h : ChooseAccess s) : LinkedExecution (imageAt base) s (chooseEvents s) (chosen s) := by
  have step := choose_effect s h
  have observed := choose_events s h
  obtain ⟨ev,run⟩ := fragment_replay choose_checked pc image (by rw [step];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted choose_checked)
  rw [replay_observes run,observed,step] at path
  exact path

#print axioms choose_linked

end Crypto.BlsFastAggregateVerifyCached.ARM64.Wrapper
