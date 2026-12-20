import Proofs.BlsFastAggregateVerifyCached.ARMRestore

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Wrapper

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (frameReturnEvents)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.Poly1305.ARM64 (releaseLocals release_locals run_append addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)

open Crypto.Baseline (Address)

theorem finish_checked : Crypto.Poly1305.ARM64.checkStraightLine program 668 finish = true := by
  decide +kernel

def returnEvents (pc sp link : Address) : List InstructionObservation :=
  ⟨pc,pc+4#64,sp,sp+288#64,[]⟩ :: frameReturnEvents (pc+4#64) (sp+288#64) 96#64 link

theorem release {base : Address} {a s : State} {fast : Bool} (h : Stages.Exit fast a s)
    (pc : s.pc = base + BitVec.ofNat 64 668)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (returnEvents s.pc s.sp (a.readReg64 .lr))
      (returned s) := by
  have u := h.unwind
  have live : (returned s).status = .Running := by rw [Crypto.BlsFastAggregateVerifyCached.ARM64.release_frame];exact u.live
  have trace : decodedEvents finish s = returnEvents s.pc s.sp (a.readReg64 .lr) := by
    rw [show finish = [addImm .sp .sp 288] ++ restoreCode 96#64 from rfl,decodedEvents_append]
    change _ ++ decodedEvents BlsHashToG2Point.ARM64.finish
      (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 288) s) = _
    rw [release_locals,u.events]
    change (⟨s.pc,(Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 288) s).pc,
      s.sp,(Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 288) s).sp,[]⟩ : InstructionObservation) :: _ = _
    rw [release_locals]
    rfl
  obtain ⟨ev,run⟩ := fragment_replay finish_checked pc loaded live
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted finish_checked)
  rw [replay_observes run,trace] at linked
  exact linked

#print axioms finish_checked
#print axioms release

end Crypto.BlsFastAggregateVerifyCached.ARM64.Wrapper
