import Proofs.Ed25519PublicKey.X86SHAUpdateMemory

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.ARM64.Imported (address_delta)

private theorem sharedBaseDelta (base off target : Val) :
    base + off - (base + target) = off - target := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    base + off = off + base := BitVec.add_comm _ _
    _ = ((off - target) + target) + base := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

set_option maxRecDepth 8192 in
theorem wrapperUpdateCall_link {windows base auth s}
    (c : SeedWrapperInitMemory (imageBase windows base .sha512) auth s)
    (ref : SeedInitReferenceRead (imageBase windows base .sha512) s)
    (target : canonical (imageBase windows base .sha512 + 176#64) = true) :
    (wrapperUpdateEntry s).mem.readSize .q ((wrapperUpdateEntry s).regs.get .rsp) =
      imageBase windows base .sha512 + 42#64 := by
  have call := (seedWrapper_updateDispatch c ref target).call
  have seen := seedCall_replays wrapperImage _ auth (wrapperUpdateSite s) 37 134#64
    (by decide) wrapper_calls.2.1 call
  rw [show (wrapperUpdateEntry s).mem.readSize .q ((wrapperUpdateEntry s).regs.get .rsp) = _ from seen.returnWord,
    call.site, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem wrapperUpdateCopied_link {s : Cpu} {base : Val} (entry : WrapperUpdateEntryView base s)
    (data : SeedUpdateData (wrapperUpdateEntry s))
    {auth : Authority} (front : SHAUpdateCopyFront (base + 176#64) auth (wrapperUpdateEntry s))
    (link : (wrapperUpdateEntry s).mem.readSize .q ((wrapperUpdateEntry s).regs.get .rsp) = base + 42#64) :
    (updateCopied (wrapperUpdateEntry s)).mem.readSize .q
      ((updateCopied (wrapperUpdateEntry s)).regs.get .rsp + 56#64) = base + 42#64 := by
  let update := wrapperUpdateEntry s
  let sp := update.regs.get .rsp
  let copied := updateCopied update
  change copied.mem.readSize .q (copied.regs.get .rsp + 56#64) = _
  have plan := seedUpdate_control update data
  have restore : copied.regs.get .rsp + 56#64 = sp := by
    rw [show copied.regs.get .rsp = _ from plan.restoreStack, Crypto.Poly1305.X86_64.callerStack,
      BitVec.sub_sub, show 48#64 + 8#64 = 56#64 from rfl, BitVec.sub_add_cancel]
  rw [restore, ← link]
  apply Mem.readN_congr
  intro j hj
  let p := sp + BitVec.ofNat 64 j
  have bound : j < 8 := hj
  have ctx : update.regs.get .rdi = sp + 8#64 := by
    rw [entry.ctx, show sp = _ from entry.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have saved : 48 ≤ (p - savedBase update).toNat := by
    have addr : sp + BitVec.ofNat 64 j = (sp - 48#64) + BitVec.ofNat 64 (48 + j) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [show p = _ from addr, savedBase, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64)]
    omega
  have count : 8 ≤ (p - (update.regs.get .rdi + 64#64)).toNat := by
    rw [ctx, BitVec.add_assoc, show 8#64 + 64#64 = 72#64 from rfl, show p = _ from rfl, sharedBaseDelta]
    exact (show ∀ j : Fin 8, 8 ≤ (BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) ⟨j, bound⟩
  have buffer : 32 ≤ (p - (update.regs.get .rdi + 72#64)).toNat := by
    rw [ctx, BitVec.add_assoc, show 8#64 + 72#64 = 80#64 from rfl, show p = _ from rfl, sharedBaseDelta]
    exact (show ∀ j : Fin 8, 32 ≤ (BitVec.ofNat 64 j.val - 80#64).toNat by decide +kernel) ⟨j, bound⟩
  exact updateCopied_keepsRead data front p saved count buffer

end Crypto.Ed25519.PublicKey.X86_64
