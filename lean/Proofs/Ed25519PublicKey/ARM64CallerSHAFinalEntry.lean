import Proofs.Ed25519PublicKey.ARM64CallerSHAUpdateReturn
import Proofs.SHA512Block.ARM64SeedWrapperOutput

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

abbrev callerSHAFinalState (windows : Bool) (s : Arm64.State) :=
  wrapperFinalEntry (callerSHAState windows s)

structure CallerSHAFinalEntry (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  path : LinkedPath s (callerSHAFinalState windows s)
  text : (seedFinalProgram (base + 832#64 + expandHashOffset windows + 384#64)).CodeLoaded
    (callerSHAFinalState windows s).mem
  pc : (callerSHAFinalState windows s).pc = base + 832#64 + expandHashOffset windows + 384#64
  running : (callerSHAFinalState windows s).status = .Running
  stack : (callerSHAFinalState windows s).sp = s.sp - 752#64
  frame : SeedFrameGrants (callerSHAFinalState windows s)
  context : (callerSHAFinalState windows s).readReg64 .x0 = s.sp - 752#64
  destination : (callerSHAFinalState windows s).readReg64 .x1 = s.sp - 288#64

private theorem update_link (s : Arm64.State) :
    (wrapperUpdateEntry s).readReg64 .lr = (wrapperUpdateEntry s).pc - 100#64 := by
  have view (site : Arm64.State) :
      (wrapperCallee .update site).readReg64 .lr = (wrapperCallee .update site).pc - 100#64 := by
    change site.pc + 4#64 = site.pc + 104#64 - 100#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact view (wrapperUpdateSite s)

private theorem localLinked {code : List Arm64.Instr}
    (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

private theorem updatePath_linked {base : Word} {s t : Arm64.State} (path : UpdatePath base s t) :
    LinkedPath s t := by
  obtain ⟨_, _, native, allowed⟩ := path
  exact LinkedPath.from native (localLinked allowed)

private theorem prepareFinal {base : Word} {s : Arm64.State}
    (pc : (wrapperUpdated s).pc = base + 60#64)
    (text : (seedWrapperProgram base).CodeLoaded (wrapperUpdated s).mem)
    (live : (wrapperUpdated s).status = .Running) :
    LinkedPath (wrapperUpdated s) (wrapperFinalEntry s) ∧
      (wrapperFinalEntry s).pc = base + 384#64 ∧ (wrapperFinalEntry s).status = .Running := by
  have args := (nextArguments_control (wrapperUpdated s)).2
  have argsLive := args.2.trans live
  have checked := wrapperArgs_decodes.2.2.1
  obtain ⟨_, prep⟩ := fragment_replay checked pc text argsLive
  have site : (wrapperFinalSite s).pc = base + 68#64 := by
    rw [show (wrapperFinalSite s).pc = _ from args.1, pc, BitVec.add_assoc]
    rfl
  obtain ⟨branch, view⟩ := wrapperCall_replays .finalize base (wrapperFinalSite s) site
    (prep.keeps_code (checkStraightLine_permitted checked) text) argsLive
  have branchForms : [WrapperCall.finalize.branch].all linkedInstruction = true := by decide +kernel
  exact ⟨(LinkedPath.from prep (localLinked (checkStraightLine_permitted checked))).trans (LinkedPath.from branch branchForms),
    view.entry, view.status.trans argsLive⟩

set_option maxRecDepth 8192 in
theorem publicKey_shaFinalEntry {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (stage : CallerSHAUpdateStage windows base s)
    (wrapperText : (seedWrapperProgram (base + 832#64 + expandHashOffset windows)).CodeLoaded s.mem)
    (finalText : (seedFinalProgram (base + 832#64 + expandHashOffset windows + 384#64)).CodeLoaded s.mem) :
    CallerSHAFinalEntry windows base s := by
  let sha := callerSHAState windows s
  let up := callerSHAUpdateState windows s
  let wb := base + 832#64 + expandHashOffset windows
  let fin := callerSHAFinalState windows s
  have place := publicKey_shaUpdatePlacement call stage
  have replay := seedUpdate_replays (wb + 160#64) up place stage.entry stage.text stage.running
  have updated := stage.path.trans (updatePath_linked replay)
  have abi := seedFrame_leave .update up _ place.epilogue
  have backPC : (wrapperUpdated sha).pc = wb + 60#64 := by
    have link : up.readReg64 .lr = up.pc - 100#64 := update_link sha
    have returns : (wrapperUpdated sha).pc = up.readReg64 .lr := abi.returns
    rw [returns, link, stage.entry, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  obtain ⟨es, before⟩ := updated
  obtain ⟨finalPath, pc, alive⟩ := prepareFinal backPC (before.keepsCode wrapperText) (abi.status.trans stage.running)
  have prefixAll := (show LinkedPath s (wrapperUpdated sha) from ⟨es, before⟩).trans finalPath
  obtain ⟨events, native⟩ := prefixAll
  have path : LinkedPath s fin := ⟨events, native⟩
  have result := contextFinal sha
  have finalSP : fin.sp = s.sp - 752#64 := result.2.1.trans (abi.stack.trans stage.stack)
  have frame := (snapshotFrame_fromStack 752 call.available (beq_iff_eq.mp call.aligned)
    (by decide) (by decide) finalSP ((initStackRights call).transport path)).1
  have rootAligned := beq_iff_eq.mp call.aligned
  have bottom := subAligned s.sp 96 (by have := call.available; omega) (by decide) rootAligned
  have rootFrame := publicKeySaved_effect s call.aligned bottom (fun i =>
    (publicKey_savedSlot_grants windows s call.available call.read call.stable call.write i).2)
  have rootDst := (publicKeyExpand_arguments s).2.1.trans rootFrame.1
  have digestDst := (expandSHAEntry_destination windows (publicKeyExpandEntry s)).1.trans rootDst
  exact ⟨path, native.keepsCode finalText, pc, alive, finalSP, ⟨frame.aligned, frame.frameAligned, frame.write⟩,
    result.1.trans (abi.stack.trans stage.stack), (wrapperFinal_destinationFromUpdate sha place).trans digestDst⟩

private theorem updatedCountAtContext (s : Arm64.State) (a : SeedUpdatePlacement s)
    (ctx : (updateSaved s).readReg64 .x0 = s.sp) :
    (updateReturned s).mem.read64 (s.sp + 64#64) = 32#64 := by
  have front := updateFront_effect (updateSaved s) a.front
  have args := updateTail_effect (updateFrontDone s) front.count
  have mem : (updateCopyStart s).mem = (updateSaved s).mem.write64 (s.sp + 64#64) 32#64 := by
    rw [show (updateCopyStart s).mem = _ from args.memory,
      show (updateFrontDone s).mem = _ from front.memory, ctx]
  have ptr : (updateCopyStart s).readReg64 .x11 = s.sp + 72#64 :=
    (updateCopiedDestination s a).trans (congrArg (· + 72#64) ((seedFrame_enter .update s a.prologue).first.symm.trans ctx))
  have copyKeeps : (updateCopied s).mem.read64 (s.sp + 64#64) = (updateCopyStart s).mem.read64 (s.sp + 64#64) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    apply (copySeedBuffer_data (updateCopyStart s) a.copy).2.2
    rw [ptr, BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add,
      show s.sp + 72#64 = s.sp + BitVec.ofNat 64 72 from rfl, shifted_delta,
      BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := j.isLt; omega : 64 + j.val < 2^64), Nat.mod_eq_of_lt (by decide : 72 < 2^64)]
    rw [Nat.mod_eq_of_lt (by have := j.isLt; omega : 2^64 - 72 + (64 + j.val) < 2^64)]
    omega
  have returnedMem := (updateRestores s a).2
  rw [returnedMem, copyKeeps, mem]
  simpa [Crypto.HMACSHA256.ARM64.writeWords] using
    (Crypto.HMACSHA256.ARM64.writeWords_word (updateSaved s).mem (s.sp + 64#64) (fun _ => 32#64) 1 0
      (by decide) (by decide))

set_option maxRecDepth 8192 in
theorem publicKey_shaFinalCount {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (stage : CallerSHAUpdateStage windows base s) :
    (callerSHAFinalState windows s).mem.read64 ((callerSHAFinalState windows s).sp + 64#64) = 32#64 := by
  let up := callerSHAUpdateState windows s
  let sha := callerSHAState windows s
  have place := publicKey_shaUpdatePlacement call stage
  have control := contextFinal sha
  rw [show (callerSHAFinalState windows s).mem = _ from control.2.2,
    show (callerSHAFinalState windows s).sp = _ from control.2.1]
  rw [show (wrapperUpdated sha).sp = up.sp from (updateRestores up place).1]
  exact updatedCountAtContext up place (stage.context.trans stage.stack.symm)

end Crypto.Ed25519.PublicKey.ARM64
