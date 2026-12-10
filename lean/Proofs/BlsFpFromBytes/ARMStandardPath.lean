import Proofs.BlsFpMul.ARMStandardPath
import Proofs.BlsFpFromBytes.ARMStandardReturn
import Proofs.BlsFpFromBytes.ARMStandardReject
import Proofs.ARM64.LinkedExecution

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64 (State)
open Crypto.BlsFpFromBytes.Standard
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted fragment_replay localInstruction local_codeLoaded routineImage)

theorem before_site {base : Word} (c : Invocation base) (valid : c.valid) :
    (prepared c.cpu).pc = base + BitVec.ofNat 64 arm64CallOffset := by
  change (decided c.cpu).pc + 24#64 = _
  rw [decision_pc, if_pos valid, BitVec.add_assoc]; rfl

private theorem branch_mem_at {base : Word} (s : State)
    (site : s.pc = base + BitVec.ofNat 64 arm64CallOffset) :
    (runDecoded [call] s).mem = s.mem := by
  rw [call_effect s base site]
  rfl

set_option maxRecDepth 32768 in
theorem branch_memory {base : Word} (c : Invocation base) (valid : c.valid) :
    (called c.cpu).mem = (prepared c.cpu).mem :=
  branch_mem_at (prepared c.cpu) (before_site c valid)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem fetched_branch {base : Word} (c : Invocation base) (valid : c.valid)
    (live : (prepared c.cpu).status = .Running)
    (loaded : (codeImage base).CodeLoaded (prepared c.cpu).mem) :
    LinkedExecution (imageAt base) (prepared c.cpu) [instructionObservation call (prepared c.cpu)] (called c.cpu) := by
  have relative : ((prepared c.cpu).pc - base).toNat = arm64CallOffset := by
    rw [before_site c valid, address_delta]
    rfl
  have declared : (codeImage base).fetch (prepared c.cpu).pc = some call := by
    change (((codeImage base).readWordOff ((prepared c.cpu).pc - base).toNat).bind Arm64.decode) = _
    rw [relative]
    change Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) arm64CallOffset = some call
    decide +kernel
  have jump : Crypto.ChaCha20.ARM64.execute call (prepared c.cpu) = called c.cpu := rfl
  have done : (Crypto.ChaCha20.ARM64.execute call (prepared c.cpu)).status = .Running :=
    (congrArg State.status jump).trans (call_ready c valid).live
  have taken : LinkedExecution (imageAt base) (prepared c.cpu) [instructionObservation call (prepared c.cpu)]
      (Crypto.ChaCha20.ARM64.execute call (prepared c.cpu)) :=
    LinkedExecution.step (imageAt := imageAt base) (routine := Image.parser) (.call _) live declared
      (loaded_fetch_of_fetch loaded declared) (.nil _ done)
  exact jump ▸ taken

private theorem preserve_other_image {running saved : Arm64.Program} {s t : State} {ops : List Arm64.Instr}
    {events : List InstructionObservation} (path : Replay running s ops events t)
    (admitted : ops.all localInstruction = true) (loaded : saved.CodeLoaded s.mem) : saved.CodeLoaded t.mem := by
  induction path with
  | nil => exact loaded
  | @step state _ instruction _ _ _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at admitted
    exact ih admitted.2 (local_codeLoaded instruction admitted.1 state loaded)

structure AcceptPath {base : Word} (c : Invocation base) (entryEvents setup body after : List InstructionObservation) : Prop where
  entry : Replay (codeImage base) c.cpu (beforeTest ++ [test]) entryEvents (decided c.cpu)
  prepare : Replay (codeImage base) (decided c.cpu) validSetup setup (prepared c.cpu)
  multiply : Replay (imageAt base .multiply) (called c.cpu) Crypto.BlsFpMul.ARM64.stagedCode body (multiplied c.cpu)
  tail : Replay (codeImage base) (multiplied c.cpu) (tail 0) after (finished c.cpu)
  linked : LinkedExecution (imageAt base) c.cpu
    (entryEvents ++ setup ++ [instructionObservation call (prepared c.cpu)] ++ body ++ after) (finished c.cpu)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem accept_path {base : Word} (c : Invocation base) (valid : c.valid) (ready : CallReady c)
    (pc : (multiplied c.cpu).pc = base + 144#64) (live : (multiplied c.cpu).status = .Running)
    (frame : ReturnFrame c) :
    ∃ entryEvents setup body after, AcceptPath c entryEvents setup body after := by
  have first := decided_effect c
  have decisionLive := (decision_status c.cpu).trans c.live
  have startPC : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨entryEvents, start⟩ := fragment_replay prefix_decodes startPC c.image
    ((congrArg State.status first).trans decisionLive)
  rw [first] at start
  have allowedEntry := checkStraightLine_permitted prefix_decodes
  have prefixCode := start.keeps_code allowedEntry c.image
  have prefixMultiply := preserve_other_image start allowedEntry c.multiplyImage
  have acceptPC : (decided c.cpu).pc = base + BitVec.ofNat 64 116 := by rw [decision_pc, if_pos valid]
  have setup := prepared_effect c
  have setupLive : (prepared c.cpu).status = .Running := (prepared_status c.cpu).trans decisionLive
  obtain ⟨prepare, args⟩ := fragment_replay setup_decodes acceptPC prefixCode
    ((congrArg State.status setup).trans setupLive)
  rw [setup] at args
  have allowedSetup := checkStraightLine_permitted setup_decodes
  have entryCode := args.keeps_code allowedSetup prefixCode
  have entryMultiply := preserve_other_image args allowedSetup prefixMultiply
  have calleeCode : (imageAt base .multiply).CodeLoaded (called c.cpu).mem :=
    (congrArg (imageAt base .multiply).CodeLoaded (branch_memory c valid)).mpr entryMultiply
  have activeCode : (codeImage base).CodeLoaded (called c.cpu).mem :=
    (congrArg (codeImage base).CodeLoaded (branch_memory c valid)).mpr entryCode
  have calleePC : (called c.cpu).pc = multiplyBase base + BitVec.ofNat 64 0 := by simpa using ready.code
  obtain ⟨body, middle⟩ := fragment_replay Crypto.BlsFpMul.ARM64.StandardCall.image_decodes calleePC calleeCode live
  change Replay (imageAt base .multiply) (called c.cpu) _ _ (multiplied c.cpu) at middle
  have allowedMultiply := checkStraightLine_permitted Crypto.BlsFpMul.ARM64.StandardCall.image_decodes
  have returnCode := preserve_other_image middle allowedMultiply activeCode
  obtain ⟨after, last⟩ := fragment_replay accept_decodes pc returnCode (frame.status.trans live)
  have left := replay_linked (imageAt := imageAt base) (routine := Image.parser) start allowedEntry
  have arguments := replay_linked (imageAt := imageAt base) (routine := Image.parser) args allowedSetup
  have branch := fetched_branch c valid setupLive entryCode
  have center := replay_linked (imageAt := imageAt base) (routine := Image.multiply) middle allowedMultiply
  have right := replay_linked (imageAt := imageAt base) (routine := Image.parser) last
    (checkStraightLine_permitted accept_decodes)
  exact ⟨entryEvents, prepare, body, after, start, args, middle, last,
    (((left.append arguments).append branch).append center).append right⟩

end Crypto.BlsFpFromBytes.StandardARM64
