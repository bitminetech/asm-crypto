import Proofs.KzgVerifyBlobKzgProof.ARMMoves
import Proofs.KzgVerifyBlobKzgProof.ARMDispatch

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Wrapper

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage fragment_replay checkStraightLine_permitted)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Crypto.KzgVerifyBlobKzgProof.Image

open Crypto.BlsExpandMessageXmd.ARM64 (load)

def failurePC : Phase → Nat
  | .commitment => 280
  | .parse => 220
  | .proof => 312
  | .verify => 216

def testOps (c : Phase) : List Instr :=
  [.cbz .W64 true .x0 (BitVec.ofNat 64 (failurePC c - returnPC c))]

theorem test_checked (c : Phase) (check : c ≠ .verify) :
    checkStraightLine (routineImage arm64Instructions) (returnPC c) (testOps c) = true := by
  cases c <;> first | contradiction | decide +kernel

def tested (c : Phase) (s : State) :=
  s.setPC (s.pc + if s.readReg64 .x0 = 0 then 4#64 else BitVec.ofNat 64 (failurePC c - returnPC c))

theorem test_effect (c : Phase) (s : State) :
    runDecoded (testOps c) s = tested c s := by
  simp (config := {decide := true}) [testOps,runDecoded,tested,execInstWithSvc,State.readReg,
    State.advancePC,State.setPC]
  split <;> rfl

def testLog (c : Phase) (s : State) : List InstructionObservation :=
  [⟨s.pc,(tested c s).pc,s.sp,s.sp,[]⟩]

theorem test_events (c : Phase) (s : State) : decodedEvents (testOps c) s = testLog c s := by
  rw [testLog,← test_effect]
  simp [testOps,runDecoded,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    State.advancePC,State.setPC]
  split <;> rfl

theorem test_linked {base : BitVec 64} (c : Phase) (s : State)
    (localTest : c ≠ .verify) (pc : s.pc = base + BitVec.ofNat 64 (returnPC c))
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (testLog c s) (tested c s) := by
  obtain ⟨ev,run⟩ := fragment_replay (test_checked c localTest) pc image (by rw [test_effect]; exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted (test_checked c localTest))
  rw [replay_observes run,test_events,test_effect] at path
  exact path

#print axioms test_checked
#print axioms test_effect
#print axioms test_events
#print axioms test_linked

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Wrapper
