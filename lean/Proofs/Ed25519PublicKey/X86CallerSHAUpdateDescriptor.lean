import Proofs.Ed25519PublicKey.X86SHAUpdateDescriptorAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state)
open Crypto.Ed25519.PublicKey (CallerGeometry)

set_option maxRecDepth 8192 in
theorem publicKeySHA_updateDescriptorMemory {windows base auth s seed}
    (caller : CallerSHAUpdateMemory windows base auth s) (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (descriptor : ∀ j < 16, canonical ((s.regs.get .rsp - 368#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((s.regs.get .rsp - 368#64) + BitVec.ofNat 64 j))
    (count : ∀ j < 8, canonical ((s.regs.get .rsp - 584#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((s.regs.get .rsp - 584#64) + BitVec.ofNat 64 j) ∧
      auth.writable ((s.regs.get .rsp - 584#64) + BitVec.ofNat 64 j)) :
    SHAUpdateDescriptorMemory (imageBase windows base .sha512 + 176#64) auth
      (updateSaved (wrapperUpdateEntry (expandSHAEntry windows (publicExpandEntry s)))) := by
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let update := wrapperUpdateEntry sha
  let saved := updateSaved update
  have start := publicKeySHAUpdate_saveMemory caller seedData geometry
  have save := seedUpdate_saveFromMemory start
  have init := publicKeySHAInit_memory caller.init seedData
  have reference := publicKeySHA_initReferenceRead caller.init seedData geometry
  have target : canonical (imageBase windows base .sha512 + 176#64) = true := by
    simpa using (caller.updateCode.code 0 (by decide +kernel)).1
  have entry := seedWrapperUpdate_entryView init reference target
  have step := caller_enter_execution update 8#64 4 entry.live
  have view := entered_caller_state update 8#64 4
  have ready : saved.ms = none := by rw [show saved = _ from step, view.1]; exact entry.live
  have pc : saved.rip = (imageBase windows base .sha512 + 176#64) + 14#64 := by
    rw [show saved = _ from step, view.2.1, entry.pc]
    rfl
  have regs := updateSave_regs entry.live
  have shaSP : sha.regs.get .rsp = s.regs.get .rsp - 384#64 := by
    rw [show sha.regs.get .rsp = _ from seedData.data.stack,
      (publicKeyExpandEntry_fromMemory caller.init.expand.top).stack, BitVec.sub_sub]
    rfl
  have desc : saved.regs.get .rsi + 8#64 = s.regs.get .rsp - 368#64 := by
    rw [regs.2, entry.descriptor, show sha.regs.get .rdi = _ from seedData.data.descriptor,
      (publicKeyExpandEntry_fromMemory caller.init.expand.top).stack, BitVec.sub_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have ctx : saved.regs.get .rdi + 64#64 = s.regs.get .rsp - 584#64 := by
    rw [regs.1, entry.ctx, shaSP, BitVec.sub_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact ⟨ready, pc, fragment_keepsText save start.code start.text, start.code,
    fun j fit => by rw [desc]; exact descriptor j fit,
    fun j fit => by rw [ctx]; exact count j fit⟩

end Crypto.Ed25519.PublicKey.X86_64
