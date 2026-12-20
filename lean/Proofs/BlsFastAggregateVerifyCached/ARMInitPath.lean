import Proofs.BlsFastAggregateVerifyCached.ARMPrepare
import Proofs.BlsFastAggregateVerifyCached.ARMHeaderReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Crypto.Baseline (Address)

theorem init_path (base : Address) (s : State)
    (code : (imageAt base .wrapper).CodeLoaded s.mem) (pc : s.pc = base + 92#64)
    (live : (prepared s).status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents setup s) (prepared s) := by
  rw [← prepared_code] at live ⊢
  obtain ⟨ev,run⟩ := fragment_replay setup_checked pc code live
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted setup_checked)
  rw [replay_observes run] at path
  exact path

theorem first_events (s : State) : decodedEvents [firstKey] s = [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩] :=
  rfl

theorem setup_public (s t : State) (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (gs : InitGrants (runDecoded [firstKey] s)) (gt : InitGrants (runDecoded [firstKey] t)) :
    decodedEvents setup s = decodedEvents setup t := by
  obtain ⟨_,_,_,_,ss,ps,_⟩ := first_effect s
  obtain ⟨_,_,_,_,st,pt,_⟩ := first_effect t
  have h := init_public (by rw [ps,pt,pc]) (by rw [ss,st,stack]) gs gt
  rw [show setup = [firstKey] ++ initCode by rfl,decodedEvents_append,decodedEvents_append,
    h,first_events,first_events,pc,stack]

#print axioms init_path
#print axioms first_events
#print axioms setup_public

end Crypto.BlsFastAggregateVerifyCached.ARM64
