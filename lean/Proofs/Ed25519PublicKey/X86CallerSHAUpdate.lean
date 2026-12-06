import Proofs.Ed25519PublicKey.X86SHAUpdateLink

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Ed25519.PublicKey (CallerGeometry)

set_option maxRecDepth 8192 in
theorem publicKeySHA_updatePlacement {windows base auth s seed}
    (caller : CallerSHACopyMemory windows base auth s) (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (savedRead : ∀ j < 56, canonical ((s.regs.get .rsp - 704#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((s.regs.get .rsp - 704#64) + BitVec.ofNat 64 j)) :
    SeedUpdatePlacement (imageBase windows base .sha512 + 176#64) auth
      (wrapperUpdateEntry (expandSHAEntry windows (publicExpandEntry s))) := by
  let image := imageBase windows base .sha512
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let update := wrapperUpdateEntry sha
  let startCopy := updateCopyStart update
  let copied := updateCopied update
  have start := publicKeySHAUpdate_saveMemory caller.update seedData geometry
  have memory := publicKeySHA_updateDescriptorMemory caller.update seedData geometry caller.descriptor caller.count
  have init := publicKeySHAInit_memory caller.update.init seedData
  have ref := publicKeySHA_initReferenceRead caller.update.init seedData geometry
  have target : canonical (image + 176#64) = true := by
    simpa using (caller.update.updateCode.code 0 (by decide +kernel)).1
  have entry := seedWrapperUpdate_entryView init ref target
  have data := publicKeySHA_updateData caller.update.init seedData ref caller.update.updateCode
  have view := seedUpdate_control update data.1
  have front := seedUpdateCopyFront_fromMemory start memory data.1
  have copying := publicKeySHA_copyMemory caller seedData geometry
  have copy := seedCopy_fromMemory copying
  have finish := seedCopy_keepsText copying 32 (by decide)
  have text := fragment_keepsText (copy.guard 32 (by decide)) start.code finish
  have prefixView := seedCopyPrefix_effect startCopy view.copyInput 32 (by decide)
  have test := copyTest_effect (seedCopyPrefix startCopy 32) prefixView.live
    (by rw [prefixView.pc]; exact view.copyInput.exit)
  have canonicalReturn : canonical (image + 42#64) = true :=
    (caller.update.init.wrapperCode.code 42 (by decide +kernel)).1
  have word := wrapperUpdateCopied_link entry data.1 front (wrapperUpdateCall_link init ref target)
  have legal : canonical (copied.mem.readSize .q (copied.regs.get .rsp + 56#64)) = true := by
    rw [word]
    exact canonicalReturn
  have stack : sha.regs.get .rsp = s.regs.get .rsp - 384#64 := by
    rw [show sha.regs.get .rsp = _ from seedData.data.stack,
      (publicKeyExpandEntry_fromMemory caller.update.init.expand.top).stack, BitVec.sub_sub]
    rfl
  have readBase : copied.regs.get .rsp + 8#64 = s.regs.get .rsp - 704#64 := by
    rw [show copied.regs.get .rsp = _ from view.restoreStack, Crypto.Poly1305.X86_64.callerStack,
      entry.stack, stack, BitVec.sub_add_cancel, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have after : SHAUpdateReturnMemory (image + 176#64) auth copied :=
    ⟨test.live, view.restorePC.trans (congrArg (· + 189#64) start.pc), text, start.code, legal,
      fun j fit => by rw [readBase]; exact savedRead j fit⟩
  exact ⟨seedUpdate_saveFromMemory start, front.descriptor, front.noPartial, front.noBlocks, front.args,
    copy, seedUpdate_returnFromMemory after⟩

end Crypto.Ed25519.PublicKey.X86_64
