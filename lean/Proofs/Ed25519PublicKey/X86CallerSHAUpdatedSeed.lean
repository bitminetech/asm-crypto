import Proofs.Ed25519PublicKey.X86SHAUpdatePayloadView
import Proofs.Ed25519PublicKey.X86SHAFinalSaveAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Ed25519.PublicKey (CallerGeometry)

structure WrapperUpdatedSeed (s : Cpu) (seed : Vector UInt8 32) : Prop where
  count : (wrapperUpdated s).mem.readSize .q (s.regs.get .rsp - 200#64) = 32#64
  bytes : ∀ i : Fin 32, (wrapperUpdated s).mem.read
    (s.regs.get .rsp - 192#64 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec

set_option maxRecDepth 8192 in
theorem publicKeySHA_updatedSeed {windows base auth s seed} (caller : CallerSHACopyMemory windows base auth s)
    (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)) :
    WrapperUpdatedSeed (expandSHAEntry windows (publicExpandEntry s)) seed := by
  let image := imageBase windows base .sha512
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let update := wrapperUpdateEntry sha
  let sp := sha.regs.get .rsp
  have init := publicKeySHAInit_memory caller.update.init seedData
  have ref := publicKeySHA_initReferenceRead caller.update.init seedData geometry
  have needed : canonical (image + 176#64) = true := by
    simpa using (caller.update.updateCode.code 0 (by decide +kernel)).1
  have linkCanonical : canonical (image + 42#64) = true :=
    (caller.update.init.wrapperCode.code 42 (by decide +kernel)).1
  have entry : WrapperUpdateEntryView image sha := seedWrapperUpdate_entryView init ref needed
  have data := publicKeySHA_updateData caller.update.init seedData ref caller.update.updateCode
  have start := publicKeySHAUpdate_saveMemory caller.update seedData geometry
  have descriptor := publicKeySHA_updateDescriptorMemory caller.update seedData geometry caller.descriptor caller.count
  have front := seedUpdateCopyFront_fromMemory start descriptor data.1
  have link := wrapperUpdateCopied_link entry data.1 front (wrapperUpdateCall_link init ref needed)
  have ctx : update.regs.get .rdi = update.regs.get .rsp + 8#64 := by
    rw [entry.ctx, entry.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have originalDescriptor : sha.regs.get .rdi = sp + 8#64 := by
    rw [show sha.regs.get .rdi = _ from seedData.data.descriptor,
      show sp = _ from seedData.data.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have countAddr : update.regs.get .rdi + 64#64 = sp - 200#64 := by
    rw [entry.ctx]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have bufferAddr : update.regs.get .rdi + 72#64 = sp - 192#64 := by
    rw [entry.ctx]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have readAddr (i : Fin 32) :
      update.regs.get .rsi + updateOffsetWord (updateSaved update) + BitVec.ofNat 64 i.val =
        sp + BitVec.ofNat 64 (32 + i.val) := by
    rw [entry.descriptor, originalDescriptor, data.2, BitVec.add_assoc sp, BitVec.add_assoc sp]
    exact congrArg (fun k : Val => sp + k) (by rw [← show BitVec.ofNat 64 32 = 8#64 + 24#64 from rfl, ← BitVec.ofNat_add])
  have payload : SeedUpdatedPayload update := seedUpdate_payloadView data.1 front (seedUpdate_returnedView data.1 front ctx linkCanonical link) (fun i => by
    rw [readAddr i, countAddr, frameDistance sp (32 + i.val) 200 (by have := i.isLt; omega)]
    omega)
  refine ⟨by rw [← countAddr]; exact payload.count, ?_⟩
  intro i
  change (updateReturned update).mem.read (sp - 192#64 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec
  rw [← bufferAddr, payload.bytes i, readAddr i]
  have original : sha.regs.get .rdi + 24#64 + BitVec.ofNat 64 i.val = sp + BitVec.ofNat 64 (32 + i.val) := by
    rw [originalDescriptor, BitVec.add_assoc sp, BitVec.add_assoc sp]
    exact congrArg (fun k : Val => sp + k) (by rw [← show BitVec.ofNat 64 32 = 8#64 + 24#64 from rfl, ← BitVec.ofNat_add])
  exact (seedWrapper_updateSavedPayload init ref entry (32 + i.val) (by have := i.isLt; omega)).trans
    ((congrArg sha.mem.read original.symm).trans (seedData.bytes i))

end Crypto.Ed25519.PublicKey.X86_64
