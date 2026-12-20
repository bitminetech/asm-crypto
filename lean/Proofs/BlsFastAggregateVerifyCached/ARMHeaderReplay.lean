import Proofs.BlsFastAggregateVerifyCached.ARMPrologue
import Proofs.BlsFastAggregateVerifyCached.ARMGate

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Wrapper

open Crypto.Baseline (Address)
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

def headerEvents (s : State) :=
  observations s.pc s.sp (afterGate s).pc
    [load (s.readReg64 .x3+16#64),[],[],load (s.readReg64 .x5),[]]

structure HeaderAccess (s : State) : Prop where
  msg : s.mem.canRead (s.readReg64 .x3+16#64) 8 = true
  scratch : s.mem.canRead (s.readReg64 .x5) 8 = true

theorem header_linked {base : Address} (s : State) (pc : s.pc = base + 32#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (h : HeaderAccess s) : LinkedExecution (imageAt base) s (headerEvents s) (afterGate s) := by
  have step := gate_effect s h.msg h.scratch
  have observed := gate_events s h.msg h.scratch
  obtain ⟨ev,run⟩ := fragment_replay gate_checked pc image (by rw [step];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted gate_checked)
  rw [replay_observes run,observed,step] at path
  exact path

#print axioms header_linked

end Crypto.BlsFastAggregateVerifyCached.ARM64.Wrapper
