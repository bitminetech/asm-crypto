import Proofs.Ed25519PublicKey.X86CallerSHAFinalTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64

structure WrapperPublicCursors (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  site : (wrapperInitSite s).regs.get .rsp = s.regs.get .rsp - 264#64
  initPC : (wrapperInitEntry s).rip = base + 80#64
  initDest : (wrapperInitEntry s).regs.get .rdi = s.regs.get .rsp - 264#64
  initSP : (wrapperInitEntry s).regs.get .rsp = s.regs.get .rsp - 272#64
  initReturn : (wrapperInitialized s).rip = base + 31#64
  updateSite : (wrapperUpdateSite s).regs.get .rsp = s.regs.get .rsp - 264#64
  updatePC : (wrapperUpdateEntry s).rip = base + 176#64
  updateSP : (wrapperUpdateEntry s).regs.get .rsp = s.regs.get .rsp - 272#64
  updateCtx : (wrapperUpdateEntry s).regs.get .rdi = s.regs.get .rsp - 264#64
  updateDesc : (wrapperUpdateEntry s).regs.get .rsi = s.regs.get .rsp + 8#64
  offset : updateOffsetWord (updateSaved (wrapperUpdateEntry s)) = 24#64
  updateData : SeedUpdateData (wrapperUpdateEntry s)
  updateReturn : (wrapperUpdated s).rip = base + 42#64
  finalSite : (wrapperFinalSite s).regs.get .rsp = s.regs.get .rsp - 264#64

set_option maxRecDepth 16384 in
theorem callerWrapper_cursors {windows base auth s seed}
    (caller : CallerSHAFinalMemory windows base auth s)
    (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)) :
    WrapperPublicCursors (imageBase windows base .sha512) (expandSHAEntry windows (publicExpandEntry s)) := by
  let image := imageBase windows base .sha512
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let update := wrapperUpdateEntry sha
  have init := publicKeySHAInit_memory caller.copy.update.init seedData
  have ref := publicKeySHA_initReferenceRead caller.copy.update.init seedData geometry
  have needed : canonical (image + 176#64) = true := by
    simpa using (caller.copy.update.updateCode.code 0 (by decide +kernel)).1
  have initSite := wrapperInitSite_view init
  have initEntry := seedWrapperInit_entryView init
  have initialized := seedWrapper_initializedView init ref
  have args := updateReady_effect (wrapperInitialized sha) initialized.live
  have entry := seedWrapperUpdate_entryView init ref needed
  have data := publicKeySHA_updateData caller.copy.update.init seedData ref caller.copy.update.updateCode
  have start := publicKeySHAUpdate_saveMemory caller.copy.update seedData geometry
  have descriptor := publicKeySHA_updateDescriptorMemory caller.copy.update seedData geometry caller.copy.descriptor caller.copy.count
  have front := seedUpdateCopyFront_fromMemory start descriptor data.1
  have link := wrapperUpdateCopied_link entry data.1 front (wrapperUpdateCall_link init ref needed)
  have ctx : update.regs.get .rdi = update.regs.get .rsp + 8#64 := by
    rw [entry.ctx, entry.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have returned := seedUpdate_returnedView data.1 front ctx
    (caller.copy.update.init.wrapperCode.code 42 (by decide +kernel)).1 link
  have final := (publicKeySHA_finalDispatch caller seedData geometry).place
  have lastCall := seedCall_replays wrapperImage image auth (wrapperFinalSite sha) 48 347#64
    (by decide) wrapper_calls.2.2.1 final.call
  refine ⟨init.pc, initSite.sp, initEntry.pc, initEntry.state, initEntry.stack, initialized.pc,
    args.2.2.1.trans initialized.stack, entry.pc, entry.stack, entry.ctx, ?_, data.2, data.1, returned.pc, ?_⟩
  · rw [entry.descriptor, seedData.data.descriptor, seedData.data.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · have same := congrArg (· + 8#64) (lastCall.stack.symm.trans final.stack)
    change (wrapperFinalSite sha).regs.get .rsp - 8#64 + 8#64 = sha.regs.get .rsp - 272#64 + 8#64 at same
    rw [BitVec.sub_add_cancel] at same
    exact same.trans (by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)

set_option maxRecDepth 8192 in
theorem callerWrapper_traceMatch {base s t} (p : WrapperPublicCursors base s) (q : WrapperPublicCursors base t)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (finish : SeedFinalPublicMatch (wrapperFinalEntry s) (wrapperFinalEntry t))
    (returnPC : (wrapperFinalized s).rip = (wrapperFinalized t).rip)
    (returnSP : (wrapperFinalized s).regs.get .rsp = (wrapperFinalized t).regs.get .rsp) :
    SeedWrapperPublicMatch s t := by
  have saved := congrArg (· - 264#64) sp
  have called := congrArg (· - 272#64) sp
  exact ⟨p.pc.trans q.pc.symm, sp, p.site.trans (saved.trans q.site.symm),
    p.initPC.trans q.initPC.symm, p.initDest.trans (saved.trans q.initDest.symm),
    p.initSP.trans (called.trans q.initSP.symm), p.initReturn.trans q.initReturn.symm,
    p.updateSite.trans (saved.trans q.updateSite.symm), p.updatePC.trans q.updatePC.symm,
    p.updateSP.trans (called.trans q.updateSP.symm), p.updateCtx.trans (saved.trans q.updateCtx.symm),
    p.updateDesc.trans ((congrArg (· + 8#64) sp).trans q.updateDesc.symm),
    p.offset.trans q.offset.symm, p.updateData, q.updateData, p.updateReturn.trans q.updateReturn.symm,
    p.finalSite.trans (saved.trans q.finalSite.symm), finish, returnPC, returnSP⟩

end Crypto.Ed25519.PublicKey.X86_64
