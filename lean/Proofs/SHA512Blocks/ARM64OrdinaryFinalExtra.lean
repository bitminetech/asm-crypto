import Proofs.SHA512Blocks.ARM64OrdinaryFinalBorrow

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.SHA512Blocks.ARM64 (PubliclyAgrees)
open Crypto.SHA512Block.ARM64 (FinalReplay finalStarted seedSkipCode)
open Crypto.SHA512OneShot.ARM64 (padBlock padBlock_result padBranch_effect)

def Invocation.finalSelected {base : Word} (call : Invocation base) := paddingBranch call.finalEntryState call.lengthWord
def Invocation.extraEntryState {base : Word} (call : Invocation base) := extraEntry call.finalSelected
def Invocation.afterExtra {base : Word} (call : Invocation base) := extraReturned call.finalEntryState call.lengthWord

structure OrdinaryFinalSelection (base : Word) (call : Invocation base) : Prop where
  path : LinkedPath call.view call.finalSelected
  replay : FinalReplay Crypto.SHA512CallerRebindImage.ARM64.final (base + 464#64) call.finalEntryState call.finalSelected
  pc : call.finalSelected.pc = base + 464#64 + (if call.lengthWord.toNat % 128 < 112 then 128#64 else 92#64)
  running : call.finalSelected.status = .Running
  text : (final (base + 464#64)).CodeLoaded call.finalSelected.mem
  stack : call.finalSelected.sp = call.view.sp - 400#64
  context : call.finalSelected.readReg64 .x19 = call.view.sp - 304#64
  output : call.finalSelected.readReg64 .x20 = call.view.readReg64 .x1
  buffer : call.finalSelected.readReg64 .x21 = call.view.sp - 304#64 + 72#64

set_option maxRecDepth 8192 in
theorem ordinaryFinalSelection {base : Word} (call : Invocation base) : OrdinaryFinalSelection base call := by
  let s := call.finalEntryState
  let length := call.lengthWord
  let padded := padBlock call.finalStart (length.toNat % 128)
  have entry := ordinaryFinalSite call
  have start := ordinaryPaddingSite call
  obtain ⟨path, position, live⟩ := finalThroughPad s entry.frame start.grants entry.pc entry.text entry.running
  have links : LinkedPath s call.finalSelected := by
    obtain ⟨_, _, nat, forms⟩ := path
    exact LinkedPath.from nat (linkLocal forms)
  have pad := padBlock_result call.finalStart length start.grants
  have choose := padBranch_effect padded length pad.storedCount
  exact ⟨entry.path.trans links, path, position, live, path.keepCode entry.text,
    choose.stack.trans (pad.stack.trans start.stack),
    choose.context.trans (pad.context.trans start.context),
    choose.output.trans (pad.output.trans start.output),
    choose.buffer.trans (pad.buffer.trans start.buffer)⟩

structure OrdinaryExtra (base : Word) (call : Invocation base) : Prop where
  inputs : OrdinaryPaddingCall call call.extraEntryState
  compression : Subcall call.extraEntryState 1#64
  returnedPath : LinkedPath call.view call.afterExtra
  returnedPC : call.afterExtra.pc = base + 464#64 + 108#64
  live : call.afterExtra.status = .Running
  code : (final (base + 464#64)).CodeLoaded call.afterExtra.mem
  clear : ∀ i : Fin 14, call.afterExtra.mem.canWrite
    (call.afterExtra.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true

private theorem extraKeepsBuffer (s : Arm64.State) : (extraEntry s).readReg64 .x21 = s.readReg64 .x21 := by
  simp (config := {decide := true}) [extraEntry, extraCall, extraArgs, extraBranch, staticCount,
    Crypto.SHA512Block.ARM64.seedCallCode, Crypto.ARM64.Imported.runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 8192 in
theorem ordinaryFinalExtra {base : Word} (call : Invocation base) (long : 112 ≤ call.lengthWord.toNat % 128) :
    OrdinaryExtra base call := by
  have selected := ordinaryFinalSelection call
  have position := selected.pc.trans (congrArg ((base + 464#64) + ·) (if_neg (by omega :
    ¬call.lengthWord.toNat % 128 < 112)))
  obtain ⟨_, dispatch⟩ := extraEntry_replays position selected.running selected.text
  have current := extraEntry_effect call.finalSelected position
  have path := selected.path.trans (LinkedPath.from dispatch (by decide +kernel))
  have pc : call.extraEntryState.pc = base + 704#64 := by
    rw [show call.extraEntryState.pc = _ from current.target, BitVec.add_assoc]
    rfl
  have count : call.extraEntryState.readReg64 .x2 = base + 2344#64 := by
    rw [show call.extraEntryState.readReg64 .x2 = _ from current.countPointer, BitVec.add_assoc]
    rfl
  have inputs : OrdinaryPaddingCall call call.extraEntryState :=
    ⟨path, current.status.trans selected.running, pc, current.stack.trans selected.stack,
      current.context.trans selected.context, current.data.trans selected.buffer, count⟩
  have admitted := ordinaryPaddingBorrow call inputs
  have agreement : PubliclyAgrees call.extraEntryState call.extraEntryState := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨_, _, replay, _, forms, _⟩ := admitted.publicTrace admitted agreement
  have result := admitted.result
  have back := path.trans (LinkedPath.from replay (linkLocal forms))
  obtain ⟨events, native⟩ := back
  have baseText := call.codeSlice (final (base + 464#64)) 464 rfl (by
    change 464 + (final 0#64).code.length ≤ 2352
    decide +kernel) call.caller.image.final
  have buffer : call.afterExtra.readReg64 .x21 = call.view.sp - 304#64 + 72#64 :=
    (result.registers.regs 21 (by decide)).trans ((extraKeepsBuffer call.finalSelected).trans selected.buffer)
  refine ⟨inputs, admitted, ⟨events, native⟩, result.returns.trans current.link, result.running.trans inputs.live,
    native.keepsCode baseText, ?_⟩
  intro i
  rw [buffer, frameAddress call.view 304 (by decide), BitVec.add_assoc, BitVec.add_assoc,
    ← show BitVec.ofNat 64 752 = 752#64 from rfl, ← show BitVec.ofNat 64 72 = 72#64 from rfl,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact native.keepsWritable _ 8 (call.spanWrite _ call.caller.memory.frameValid (fun _ hit => .inr hit)
    _ 8 (by change 752 + (72 + 8 * i.val) + 8 ≤ 1056; have := i.isLt; omega))

end Crypto.SHA512Blocks.ARM64.Caller
