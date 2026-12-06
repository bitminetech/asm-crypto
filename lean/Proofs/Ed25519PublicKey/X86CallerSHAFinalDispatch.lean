import Proofs.Ed25519PublicKey.X86SeedWrapperFinalDispatch

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey (CallerGeometry)

structure CallerSHAFinalMemory (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  copy : CallerSHACopyMemory windows base auth s
  savedRead : ∀ j < 56, canonical ((s.regs.get .rsp - 704#64) + BitVec.ofNat 64 j) = true ∧
    auth.readable ((s.regs.get .rsp - 704#64) + BitVec.ofNat 64 j)
  finalCode : CodeAuthority finalImage (imageBase windows base .sha512 + 400#64) auth
  finalBytes : loaded finalImage (imageBase windows base .sha512 + 400#64) s

structure CallerSHAFinalDispatch (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  place : SeedWrapperFinalDispatch (imageBase windows base .sha512) auth (expandSHAEntry windows (publicExpandEntry s))
  path : LinkedPath windows base auth s (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s)))
  code : CodeAuthority finalImage (imageBase windows base .sha512 + 400#64) auth
  text : loaded finalImage (imageBase windows base .sha512 + 400#64)
    (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s)))
  stack : (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))).regs.get .rsp = s.regs.get .rsp - 656#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem publicKeySHA_finalDispatch {windows base auth s seed} (caller : CallerSHAFinalMemory windows base auth s)
    (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)) :
    CallerSHAFinalDispatch windows base auth s := by
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let image := imageBase windows base .sha512
  let update := wrapperUpdateEntry sha
  have init := publicKeySHAInit_memory caller.copy.update.init seedData
  have ref := publicKeySHA_initReferenceRead caller.copy.update.init seedData geometry
  have start := publicKeySHAUpdate_saveMemory caller.copy.update seedData geometry
  have read := publicKeySHA_updateDescriptorMemory caller.copy.update seedData geometry caller.copy.descriptor caller.copy.count
  have updateTarget : canonical (image + 176#64) = true := by
    simpa using (caller.copy.update.updateCode.code 0 (by decide +kernel)).1
  have finalTarget : canonical (image + 400#64) = true := by
    simpa using (caller.finalCode.code 0 (by decide +kernel)).1
  have linkTarget : canonical (image + 42#64) = true :=
    (caller.copy.update.init.wrapperCode.code 42 (by decide +kernel)).1
  have entry : WrapperUpdateEntryView image sha := seedWrapperUpdate_entryView init ref updateTarget
  have data := publicKeySHA_updateData caller.copy.update.init seedData ref caller.copy.update.updateCode
  have front := seedUpdateCopyFront_fromMemory start read data.1
  have ctx : update.regs.get .rdi = update.regs.get .rsp + 8#64 := by
    rw [entry.ctx, entry.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have link := wrapperUpdateCopied_link entry data.1 front (wrapperUpdateCall_link init ref updateTarget)
  have returned := seedUpdate_returnedView data.1 front ctx linkTarget link
  have updateAccess := publicKeySHA_updatePlacement caller.copy seedData geometry caller.savedRead
  obtain ⟨_, _, during⟩ := seedUpdate_replays _ _ update updateAccess
  have updatePath := LinkedReplay.fromScalar (routine := .shaUpdate) (fun _ => by
    rw [(wrapperOffsets windows base).2.1]
    rfl) during
  obtain ⟨_, called⟩ := seedWrapperUpdate_linkedPath init ref updateTarget
  have done := called.append updatePath
  have prep := seedWrapper_finalDispatch init entry returned (done.keepsText init.wrapperBytes init.wrapperCode) finalTarget
  obtain ⟨_, ready, _⟩ := seedReplay_matched prep.prepare prep.prepare rfl
  have args := LinkedReplay.fromScalar (routine := .sha512) (fun _ => rfl) ready
  have call := seedCall_replays wrapperImage image auth (wrapperFinalSite sha) 48 347#64
    (by decide) wrapper_calls.2.2.1 prep.call
  have jump := linkedCall (routine := .sha512) (fun _ => rfl) call
  obtain ⟨_, earlier⟩ := linkedExpandHash caller.copy.update.init.expand
  have path := (((earlier.append done).append args).append jump)
  have sp : (wrapperFinalEntry sha).regs.get .rsp = s.regs.get .rsp - 656#64 := by
    rw [prep.stack, show sha.regs.get .rsp = _ from seedData.data.stack,
      (publicKeyExpandEntry_fromMemory caller.copy.update.init.expand.top).stack, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  exact ⟨prep, ⟨_, path⟩, caller.finalCode, path.keepsText caller.finalBytes caller.finalCode, sp⟩

end Crypto.Ed25519.PublicKey.X86_64
