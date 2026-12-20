import Proofs.BlsFastAggregateVerifyCached.ARMHit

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

theorem hit_linked {base : Address} {atPC : Nat} {delta : BitVec 64} (s : State)
    (check : Crypto.Poly1305.ARM64.checkStraightLine
      (Crypto.Poly1305.ARM64.routineImage Image.arm64Instructions) atPC (hitGate delta) = true)
    (pc : s.pc = base + BitVec.ofNat 64 atPC)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (h : s.mem.canRead (s.readReg64 .x28) 8 = true) : LinkedExecution (imageAt base) s (hitEvents s delta) (onHit delta s) := by
  have step := hit_effect s delta h
  have observed := hit_events s delta h
  obtain ⟨ev,run⟩ := fragment_replay check pc image (by rw [step];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted check)
  rw [replay_observes run,observed,step] at path
  exact path

#print axioms hit_linked

end Crypto.BlsFastAggregateVerifyCached.ARM64.Wrapper
