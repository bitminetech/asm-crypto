import Proofs.Ed25519PublicKey.X86SHASeedCopyAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Ed25519.PublicKey (CallerGeometry)

structure CallerSHACopyMemory (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  update : CallerSHAUpdateMemory windows base auth s
  descriptor : ∀ j < 16, canonical ((s.regs.get .rsp - 368#64) + BitVec.ofNat 64 j) = true ∧
    auth.readable ((s.regs.get .rsp - 368#64) + BitVec.ofNat 64 j)
  count : ∀ j < 8, canonical ((s.regs.get .rsp - 584#64) + BitVec.ofNat 64 j) = true ∧
    auth.readable ((s.regs.get .rsp - 584#64) + BitVec.ofNat 64 j) ∧
    auth.writable ((s.regs.get .rsp - 584#64) + BitVec.ofNat 64 j)
  payload : ∀ j < 32, canonical ((s.regs.get .rsp - 352#64) + BitVec.ofNat 64 j) = true ∧
    auth.readable ((s.regs.get .rsp - 352#64) + BitVec.ofNat 64 j)
  buffer : ∀ j < 32, canonical ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j) = true ∧
    auth.writable ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem publicKeySHA_copyMemory {windows base auth s seed}
    (caller : CallerSHACopyMemory windows base auth s) (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)) :
    SHASeedCopyMemory (imageBase windows base .sha512 + 176#64) auth
      (updateCopyStart (wrapperUpdateEntry (expandSHAEntry windows (publicExpandEntry s)))) := by
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let update := wrapperUpdateEntry sha
  let copy := updateCopyStart update
  have start := publicKeySHAUpdate_saveMemory caller.update seedData geometry
  have memory := publicKeySHA_updateDescriptorMemory caller.update seedData geometry caller.descriptor caller.count
  have init := publicKeySHAInit_memory caller.update.init seedData
  have ref := publicKeySHA_initReferenceRead caller.update.init seedData geometry
  have target : canonical (imageBase windows base .sha512 + 176#64) = true := by
    simpa using (caller.update.updateCode.code 0 (by decide +kernel)).1
  have entry := seedWrapperUpdate_entryView init ref target
  have data := publicKeySHA_updateData caller.update.init seedData ref caller.update.updateCode
  have view := seedUpdate_control update data.1
  have front := seedUpdateCopyFront_fromMemory start memory data.1
  have stack : sha.regs.get .rsp = s.regs.get .rsp - 384#64 := by
    rw [show sha.regs.get .rsp = _ from seedData.data.stack,
      (publicKeyExpandEntry_fromMemory caller.update.init.expand.top).stack, BitVec.sub_sub]
    rfl
  have src : copy.regs.get .rbp = s.regs.get .rsp - 352#64 := by
    rw [show copy.regs.get .rbp = _ from view.copySource, data.2, entry.descriptor,
      show sha.regs.get .rdi = _ from seedData.data.descriptor,
      (publicKeyExpandEntry_fromMemory caller.update.init.expand.top).stack, BitVec.sub_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have dst : copy.regs.get .rdi = s.regs.get .rsp - 576#64 := by
    rw [show copy.regs.get .rdi = _ from view.copyDest, entry.ctx, stack, BitVec.sub_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact ⟨front.text, start.code, view.copyPC.trans (congrArg (· + 167#64) start.pc), view.copyInput,
    fun j fit => by rw [src]; exact caller.payload j fit,
    fun j fit => by rw [dst]; exact caller.buffer j fit⟩

end Crypto.Ed25519.PublicKey.X86_64
