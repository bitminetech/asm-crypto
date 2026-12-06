import Proofs.Ed25519PublicKey.X86SeedUpdateAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey (CallerGeometry)

structure CallerSHAUpdateMemory (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  init : CallerSHAInitMemory windows base auth s
  updateBytes : loaded updateImage (imageBase windows base .sha512 + 176#64) s
  updateCode : CodeAuthority updateImage (imageBase windows base .sha512 + 176#64) auth
  save : ∀ j < 48, canonical ((s.regs.get .rsp - 704#64) + BitVec.ofNat 64 j) = true ∧
    auth.writable ((s.regs.get .rsp - 704#64) + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem seedWrapperUpdate_linkedPath {windows base auth s}
    (init : SeedWrapperInitMemory (imageBase windows base .sha512) auth s)
    (inv : SeedInitReferenceRead (imageBase windows base .sha512) s)
    (target : canonical (imageBase windows base .sha512 + 176#64) = true) :
    LinkedPath windows base auth s (wrapperUpdateEntry s) := by
  obtain ⟨_, earlier⟩ := seedWrapperInit_linkedPath init
  have dispatch := seedWrapper_updateDispatch init inv target
  obtain ⟨_, setup, _⟩ := seedReplay_matched dispatch.prepare dispatch.prepare rfl
  have stepPath := LinkedReplay.fromScalar (routine := .sha512) (fun _ => rfl) setup
  have call := seedCall_replays wrapperImage _ auth (wrapperUpdateSite s) 37 134#64
    (by decide) wrapper_calls.2.1 dispatch.call
  have jump := linkedCall (routine := .sha512) (fun _ => rfl) call
  exact ⟨_, (earlier.append stepPath).append jump⟩

set_option maxRecDepth 8192 in
theorem publicKeySHAUpdate_saveMemory {windows base auth s seed}
    (caller : CallerSHAUpdateMemory windows base auth s) (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)) :
    SHAUpdateSaveMemory (imageBase windows base .sha512 + 176#64) auth
      (wrapperUpdateEntry (expandSHAEntry windows (publicExpandEntry s))) := by
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let update := wrapperUpdateEntry sha
  have init := publicKeySHAInit_memory caller.init seedData
  have reference := publicKeySHA_initReferenceRead caller.init seedData geometry
  have target : canonical (imageBase windows base .sha512 + 176#64) = true := by
    simpa using (caller.updateCode.code 0 (by decide +kernel)).1
  have entry := seedWrapperUpdate_entryView init reference target
  have earlier := linkedExpandHash caller.init.expand
  have called := seedWrapperUpdate_linkedPath init reference target
  obtain ⟨_, path⟩ := earlier.trans called
  have stack : sha.regs.get .rsp = s.regs.get .rsp - 384#64 := by
    rw [show sha.regs.get .rsp = _ from seedData.data.stack,
      (publicKeyExpandEntry_fromMemory caller.init.expand.top).stack, BitVec.sub_sub]
    rfl
  have saveBase : update.regs.get .rsp - 48#64 = s.regs.get .rsp - 704#64 := by
    rw [show update.regs.get .rsp = _ from entry.stack, stack, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  refine ⟨entry.pc, entry.live, path.keepsText caller.updateBytes caller.updateCode, caller.updateCode, ?_⟩
  intro j fit
  rw [saveBase]
  exact caller.save j fit

end Crypto.Ed25519.PublicKey.X86_64
