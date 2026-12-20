import Proofs.BlsFastAggregateVerifyCached.ARMLocate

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



open Crypto.ARM64.Imported (runDecoded)

def keyEvents (s : State) := observations s.pc s.sp (keyState s).pc [load (s.readReg64 .x21+8#64)]

theorem key_linked {base : Address} (s : State) (pc : s.pc = base + 220#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (r8 : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true) :
    LinkedExecution (imageAt base) s (keyEvents s) (keyState s) := by
  obtain ⟨ev,run⟩ := fragment_replay key_checked pc image
    (by rw [key_effect s r8];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted key_checked)
  rw [replay_observes run,key_events s r8,key_effect s r8] at path
  exact path

def slotEvents (s : State) := observations s.pc s.sp (slotState s).pc [load (s.readReg64 .x21+16#64),[],[]]

theorem slot_linked {base : Address} (s : State) (pc : s.pc = base + 236#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (r16 : s.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true) :
    LinkedExecution (imageAt base) s (slotEvents s) (slotState s) := by
  obtain ⟨ev,run⟩ := fragment_replay slot_checked pc image
    (by rw [slot_effect s r16];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted slot_checked)
  rw [replay_observes run,slot_events s r16,slot_effect s r16] at path
  exact path

def addressEvents (s : State) := observations s.pc s.sp (located s).pc [load (s.readReg64 .x21+8#64),[],load (s.readReg64 .x21+16#64),[],[]]

theorem address_linked {base : Address} (s : State) (pc : s.pc = base + 268#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (r8 : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true) (r16 : s.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true) :
    LinkedExecution (imageAt base) s (addressEvents s) (located s) := by
  obtain ⟨ev,run⟩ := fragment_replay address_checked pc image
    (by rw [address_effect s r8 r16];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted address_checked)
  rw [replay_observes run,address_events s r8 r16,address_effect s r8 r16] at path
  exact path

#print axioms key_linked
#print axioms slot_linked
#print axioms address_linked

end Crypto.BlsFastAggregateVerifyCached.ARM64.Wrapper
