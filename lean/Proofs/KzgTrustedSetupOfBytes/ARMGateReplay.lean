import Proofs.KzgTrustedSetupOfBytes.ARMPrologue
import Proofs.KzgTrustedSetupOfBytes.ARMGate
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Wrapper

open Crypto.Baseline (Address)
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

theorem first_linked {base : Address} (s : State) (pc : s.pc = base + 44#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (h : s.mem.canRead (s.readReg64 .x19+16#64) 8 = true) : LinkedExecution (imageAt base) s (firstLog s) (firstTest s) := by
  have step := first_effect s h
  have observed := first_events s h
  obtain ⟨ev,run⟩ := fragment_replay first_shape pc image (by rw [step];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted first_shape)
  rw [replay_observes run,observed,step] at path
  exact path

theorem middle_linked {base : Address} (s : State) (pc : s.pc = base + 60#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (h : s.mem.canRead (s.readReg64 .x20+16#64) 8 = true) : LinkedExecution (imageAt base) s (middleLog s) (middleTest s) := by
  have step := middle_effect s h
  have observed := middle_events s h
  obtain ⟨ev,run⟩ := fragment_replay middle_shape pc image (by rw [step];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted middle_shape)
  rw [replay_observes run,observed,step] at path
  exact path

theorem last_linked {base : Address} (s : State) (pc : s.pc = base + 72#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (h : s.mem.canRead (s.readReg64 .x21+16#64) 8 = true) : LinkedExecution (imageAt base) s (lastLog s) (lastTest s) := by
  have step := last_effect s h
  have observed := last_events s h
  obtain ⟨ev,run⟩ := fragment_replay last_shape pc image (by rw [step];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted last_shape)
  rw [replay_observes run,observed,step] at path
  exact path

#print axioms first_linked
#print axioms middle_linked
#print axioms last_linked

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Wrapper
