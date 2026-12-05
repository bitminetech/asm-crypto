import Proofs.KzgFrFromU64.ARMReturn
import Proofs.ARM64.LinkedExecution

namespace Crypto.Kzg.FrFromU64.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted fragment_replay localInstruction local_codeLoaded routineImage)

inductive Image where
  | fromU64 | multiply

def imageAt (base : Word) : Image → Arm64.Program
  | .fromU64 => codeImage base
  | .multiply => Crypto.Kzg.FrMul.ARM64.program (multiplyBase base)

theorem before_site {base : Word} {nativeScope : State → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (entered c.cpu).pc = base + BitVec.ofNat 64 arm64CallOffset := by
  rw [(entered_result c.cpu).pc, c.pc]
  rfl

private theorem branch_mem_at {base : Word} (s : State)
    (site : s.pc = base + BitVec.ofNat 64 arm64CallOffset) :
    (runDecoded [call] s).mem = s.mem := by
  rw [call_effect base s site]
  rfl

set_option maxRecDepth 32768 in
theorem branch_memory {base : Word} {nativeScope : State → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (called c.cpu).mem = (entered c.cpu).mem :=
  branch_mem_at (entered c.cpu) (before_site c)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem fetched_branch {base : Word} {nativeScope : State → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope)
    (live : (entered c.cpu).status = .Running)
    (loaded : (codeImage base).CodeLoaded (entered c.cpu).mem) :
    LinkedExecution (imageAt base) (entered c.cpu) [instructionObservation call (entered c.cpu)] (called c.cpu) := by
  have relative : ((entered c.cpu).pc - base).toNat = arm64CallOffset := by
    rw [before_site c, address_delta]
    rfl
  have declared : (codeImage base).fetch (entered c.cpu).pc = some call := by
    change (((codeImage base).readWordOff ((entered c.cpu).pc - base).toNat).bind Arm64.decode) = _
    rw [relative]
    change Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) arm64CallOffset = some call
    decide +kernel
  have jump : Crypto.ChaCha20.ARM64.execute call (entered c.cpu) = called c.cpu := rfl
  have done : (Crypto.ChaCha20.ARM64.execute call (entered c.cpu)).status = .Running :=
    (congrArg State.status jump).trans (call_ready c).live
  have taken : LinkedExecution (imageAt base) (entered c.cpu) [instructionObservation call (entered c.cpu)]
      (Crypto.ChaCha20.ARM64.execute call (entered c.cpu)) :=
    LinkedExecution.step (imageAt := imageAt base) (routine := Image.fromU64) (.call _) live declared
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

structure Path {base : Word} {nativeScope : State → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (before body after : List InstructionObservation) : Prop where
  entry : Replay (codeImage base) c.cpu beforeCall before (entered c.cpu)
  multiply : Replay (imageAt base .multiply) (called c.cpu) Crypto.Kzg.FrMul.ARM64.code body (multiplied c.cpu)
  tail : Replay (codeImage base) (multiplied c.cpu) afterCall after (finished c.cpu)
  linked : LinkedExecution (imageAt base) c.cpu
    (before ++ [instructionObservation call (entered c.cpu)] ++ body ++ after) (finished c.cpu)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem actual_path {base : Word} {nativeScope : State → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (ready : CallReady c)
    (pc : (multiplied c.cpu).pc = base + 56#64) (live : (multiplied c.cpu).status = .Running)
    (frame : ReturnFrame c) :
    ∃ before body after, Path c before body after := by
  have prologue := entry_effect c.cpu c.entryGrants
  have startLive := (entered_result c.cpu).status.trans c.live
  have startPC : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨before, start⟩ := fragment_replay prefix_decodes startPC c.image
    ((congrArg State.status prologue).trans startLive)
  rw [prologue] at start
  have allowedEntry := checkStraightLine_permitted prefix_decodes
  have entryCode := start.keeps_code allowedEntry c.image
  have entryMultiply := preserve_other_image start allowedEntry c.multiplyImage
  have calleeCode : (imageAt base .multiply).CodeLoaded (called c.cpu).mem :=
    (congrArg (imageAt base .multiply).CodeLoaded (branch_memory c)).mpr entryMultiply
  have activeCode : (codeImage base).CodeLoaded (called c.cpu).mem :=
    (congrArg (codeImage base).CodeLoaded (branch_memory c)).mpr entryCode
  have calleePC : (called c.cpu).pc = multiplyBase base + BitVec.ofNat 64 0 := by simpa using ready.code
  obtain ⟨body, middle⟩ := fragment_replay Crypto.Kzg.FrMul.ARM64.verified_code.2 calleePC calleeCode live
  change Replay (imageAt base .multiply) (called c.cpu) _ _ (multiplied c.cpu) at middle
  have allowedMultiply := checkStraightLine_permitted Crypto.Kzg.FrMul.ARM64.verified_code.2
  have returnCode := preserve_other_image middle allowedMultiply activeCode
  obtain ⟨after, last⟩ := fragment_replay suffix_decodes pc returnCode (frame.status.trans live)
  have left := replay_linked (imageAt := imageAt base) (routine := Image.fromU64) start allowedEntry
  have branch := fetched_branch c startLive entryCode
  have center := replay_linked (imageAt := imageAt base) (routine := Image.multiply) middle allowedMultiply
  have right := replay_linked (imageAt := imageAt base) (routine := Image.fromU64) last
    (checkStraightLine_permitted suffix_decodes)
  exact ⟨before, body, after, start, middle, last, ((left.append branch).append center).append right⟩

end Crypto.Kzg.FrFromU64.ARM64
