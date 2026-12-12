import Proofs.KzgRootsOfUnity.Qualified.ARMProduct
import Proofs.Poly1305.ARM64MacTraceModel

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay checkStraightLine_permitted call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem compare_path {base : Word} {s : State} (pc : s.pc = base + 0xb8#64)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents [compareIndex, branchFinished] s) (afterCompare s) := by
  have awake : (afterCompare s).status = .Running := by rw [compare_effect]; exact live
  have decoded : checkStraightLine image 0xb8 [compareIndex, branchFinished] = true := by decide +kernel
  obtain ⟨events, replay⟩ := fragment_replay decoded pc loaded awake
  rw [replay.decoded_events] at replay
  exact replay_linked (routine := Code.roots) replay (checkStraightLine_permitted decoded)

def productEntry (s : State) := execute multiplyCall (runDecoded loopArguments s)

def productCallTrace (s : State) : List InstructionObservation :=
  decodedEvents loopArguments s ++ [instructionObservation multiplyCall (runDecoded loopArguments s)]

theorem product_entry {base : Word} {s : State} (pc : s.pc = base + 0xc0#64)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (productCallTrace s) (productEntry s) ∧
      (productEntry s).pc = multiplyBase base ∧ (productEntry s).readReg64 .lr = base + 0xd0#64 := by
  let ready := runDecoded loopArguments s
  obtain ⟨_, _, _, afterPc, _, _, active⟩ := arguments_effect s
  have preparedLive : ready.status = .Running := active.trans live
  have decoded : checkStraightLine image 0xc0 loopArguments = true := by decide +kernel
  obtain ⟨events, replay⟩ := fragment_replay decoded pc loaded preparedLive
  rw [replay.decoded_events] at replay
  have front := replay_linked (imageAt := imageAt base) (routine := Code.roots) replay
    (checkStraightLine_permitted decoded)
  have placed : ready.pc = base + BitVec.ofNat 64 arm64MultiplyCall := by
    rw [afterPc, pc, BitVec.add_assoc]
    rfl
  have branchDecoded : Crypto.Poly1305.ARM64.decodeAt image arm64MultiplyCall = some multiplyCall :=
    by decide +kernel
  have branch := wrapper_step placed (by decide) branchDecoded (front.keeps_code loaded)
    preparedLive (.call _) preparedLive
  refine ⟨front.append branch, ?_, ?_⟩
  · change ready.pc + BitVec.ofInt 64 (arm64MultiplyDelta - arm64MultiplyCall) = _
    rw [placed, multiplyBase, BitVec.add_assoc]
    rfl
  · rw [productEntry, multiplyCall, call_state]
    change ready.pc + 4#64 = _
    rw [placed, BitVec.add_assoc]
    rfl

theorem latch_path {base : Word} {s : State} (pc : s.pc = base + 0xd0#64)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents [advanceIndex, loopJump] s) (afterIteration s) ∧
      (afterIteration s).pc = base + 0xb8#64 := by
  have awake : (afterIteration s).status = .Running := by rw [after_iteration]; exact live
  have decoded : checkStraightLine image 0xd0 [advanceIndex, loopJump] = true := by decide +kernel
  obtain ⟨events, replay⟩ := fragment_replay decoded pc loaded awake
  rw [replay.decoded_events] at replay
  refine ⟨replay_linked (routine := Code.roots) replay (checkStraightLine_permitted decoded), ?_⟩
  rw [after_iteration]
  change s.pc - 24#64 = _
  rw [pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
