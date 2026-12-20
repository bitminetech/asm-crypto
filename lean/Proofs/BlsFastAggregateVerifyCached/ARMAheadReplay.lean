import Proofs.BlsFastAggregateVerifyCached.ARMAhead
import Proofs.BlsFastAggregateVerifyCached.ARMGuardReplay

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


def leftEvents (s : State) := observations s.pc s.sp (tested s).pc [[]]

theorem left_linked {base : Address} (s : State) (pc : s.pc = base + 200#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    :
    LinkedExecution (imageAt base) s (leftEvents s) (tested s) := by
  obtain ⟨ev,run⟩ := fragment_replay left_checked pc image
    (by rw [left_effect s];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted left_checked)
  rw [replay_observes run,left_events s,left_effect s] at path
  exact path

def nextEvents (s : State) := observations s.pc s.sp (peeked s).pc [load (s.readReg64 .x20),[]]

theorem next_linked {base : Address} (s : State) (pc : s.pc = base + 208#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (r : s.mem.canRead (s.readReg64 .x20) 8 = true) :
    LinkedExecution (imageAt base) s (nextEvents s) (peeked s) := by
  obtain ⟨ev,run⟩ := fragment_replay next_checked pc image
    (by rw [next_effect s r];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted next_checked)
  rw [replay_observes run,next_events s r,next_effect s r] at path
  exact path

#print axioms left_linked
#print axioms next_linked

end Crypto.BlsFastAggregateVerifyCached.ARM64.Wrapper
