import Proofs.BlsFastAggregateVerifyCached.ARMStatus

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

theorem status_linked {base : Address} (s : State) (pc : s.pc = base + 292#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (h : s.mem.canRead (s.readReg64 .x28) 8 = true) : LinkedExecution (imageAt base) s (statusEvents s) (tagged s) := by
  have step := status_effect s h
  have observed := status_events s h
  obtain ⟨ev,run⟩ := fragment_replay status_checked pc image (by rw [step];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted status_checked)
  rw [replay_observes run,observed,step] at path
  exact path

#print axioms status_linked

end Crypto.BlsFastAggregateVerifyCached.ARM64.Wrapper
