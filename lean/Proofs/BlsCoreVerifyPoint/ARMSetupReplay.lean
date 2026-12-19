import Proofs.BlsCoreVerifyPoint.ARMBlock

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.ARM64
open Crypto.BlsCoreVerifyPoint.Image

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation address_delta dataAccesses instructionObservation
  loaded_fetch_of_fetch runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine addImm call_state checkStraightLine_permitted fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

theorem body_checked (c : Chunk) :
    checkStraightLine program c.body c.ops = true := by
  cases c <;> decide +kernel


open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries series_events)

theorem setup_events (c : Chunk) (s : State) :
    decodedEvents c.setup s = setupEvents s.sp s.pc c.setup.length := by
  cases c <;> simp (config := {decide := true}) [Chunk.setup,startKey,startGenerator,startOne,
    setupEvents,decodedEvents,instructionObservation,dataAccesses,addImm,Arm64.execInstWithSvc,
    Arm64.execAddSubImm,Arm64.evalAddSub,State.writeReg,State.writeReg64,State.advancePC]

theorem setup_linked {base : Address} (c : Chunk) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 c.start)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (setupEvents s.sp s.pc c.setup.length) (runDecoded c.setup s) := by
  obtain ⟨_,path⟩ := fragment_replay (setup_checked c) pc loaded ((setup_effect base c s pc).live.trans live)
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
    (checkStraightLine_permitted (setup_checked c))
  rw [replay_observes path,setup_events] at linked
  exact linked

theorem block_linked {base : Address} (c : Chunk) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 c.body)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (rights : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) c.words)
    (done : Copied c s (block c s)) :
    LinkedExecution (imageAt base) s
      (pairEventsSeries c.pairs s.pc s.sp (s.readReg64 .x11) (s.readReg64 .x12)) (block c s) := by
  obtain ⟨_,path⟩ := fragment_replay (body_checked c) pc loaded (done.live.trans live)
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
    (checkStraightLine_permitted (body_checked c))
  rw [replay_observes path,pairs_code,series_events _ _ (by rw [show 2*c.pairs = c.words by cases c <;> rfl]; exact rights)] at linked
  rw [block,pairs_code]
  exact linked

#print axioms body_checked
#print axioms setup_events
#print axioms setup_linked
#print axioms block_linked

end Crypto.BlsCoreVerifyPoint.ARM64
