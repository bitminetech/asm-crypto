import Proofs.KzgVerifyImpl.ARMLinked

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.VerifyImpl.ARM64

open Crypto.Baseline (Address)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents enteredState
  save_code_events enter_code)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Crypto.BlsFp12Conjugate.ARM64 (move)


def captureEvents (pc sp : Address) : List InstructionObservation :=
  let top := sp - 96#64
  frameEnterEvents pc sp 96#64 ++
    [⟨pc+28#64,pc+32#64,top,top,[]⟩,⟨pc+32#64,pc+36#64,top,top,[]⟩,
     ⟨pc+36#64,pc+40#64,top,top,[]⟩,⟨pc+40#64,pc+44#64,top,top,[]⟩]

theorem capture_events (s : State) (align : s.spAligned = true)
    (aligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents entryCode s = captureEvents s.pc s.sp := by
  rw [entryCode, decodedEvents_append, save_code_events s _ align aligned write, enter_code s _ align aligned write]
  simp (config := {decide := true}) [captureEvents, enteredState, decodedEvents,
    instructionObservation, dataAccesses, move, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Crypto.Poly1305.ARM64.addImm, Arm64.execAddSubImm, Arm64.evalAddSub,
    Crypto.ARM64.Imported.addWithCarry64_add, Arm64.evalLogical, State.readReg, State.writeReg,
    State.writeReg64, State.advancePC, BitVec.add_assoc]

theorem capture_linked {base : Address} (s : State) (pc : s.pc = base)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (align : s.spAligned = true) (aligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    LinkedExecution (imageAt base) s (captureEvents base s.sp) (captured s) := by
  have effect := capture_effect s align aligned write
  obtain ⟨ev,run⟩ := fragment_replay capture_checked (by simpa using pc) image (effect.live.trans live)
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted capture_checked)
  rw [replay_observes run,capture_events _ align aligned write,pc] at linked
  exact linked

#print axioms capture_events
#print axioms capture_linked

end Crypto.Kzg.VerifyImpl.ARM64
