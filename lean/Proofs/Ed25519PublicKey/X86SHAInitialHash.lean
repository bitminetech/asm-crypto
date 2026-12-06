import Proofs.Ed25519PublicKey.X86SHAPreparedMessage

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_memory frame_saved_outside store64_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.SHA512.X86_64 (outputWord)
open Crypto.Reference.SHA512Block (initial compress seedBlock)

private theorem delta (p a b : Val) : p + a - (p + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a = a + p := BitVec.add_comm _ _
    _ = ((a - b) + b) + p := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

private theorem initWriteWord {base auth sha} (admit : SeedWrapperInitMemory base auth sha)
    (ref : SeedInitReferenceRead base sha) (i : Fin 8) :
    (wrapperInitialized sha).mem.readSize .q (sha.regs.get .rsp - 264#64 + BitVec.ofNat 64 (8 * i.val)) =
      outputWord (wrapperInitEntry sha) i.val := by
  rw [byteView_read64, (seedWrapper_initializedView admit ref).memory]
  exact writeWords_word _ _ _ 9 i.val (by have := i.isLt; omega) (by decide)

private theorem updateEntry_keepsInit (sha : Cpu) {base : Val} (entry : WrapperUpdateEntryView base sha)
    (j : Fin 64) :
    (wrapperUpdateEntry sha).mem.read (sha.regs.get .rsp - 264#64 + BitVec.ofNat 64 j.val) =
      (wrapperInitialized sha).mem.read (sha.regs.get .rsp - 264#64 + BitVec.ofNat 64 j.val) := by
  obtain ⟨w, saved⟩ := entry.memory
  rw [saved]
  apply store64_outside
  rw [BitVec.sub_eq_add_neg (sha.regs.get .rsp) 264#64, BitVec.sub_eq_add_neg (sha.regs.get .rsp) 272#64,
    BitVec.add_assoc, delta]
  exact (show ∀ j : Fin 64, 8 ≤ ((-264#64) + BitVec.ofNat 64 j.val - (-272#64)).toNat by decide +kernel) j

private theorem updateReturned_keepsInit {base auth sha link} (entry : WrapperUpdateEntryView base sha)
    (data : SeedUpdateData (wrapperUpdateEntry sha))
    (front : SHAUpdateCopyFront (base + 176#64) auth (wrapperUpdateEntry sha))
    (returned : SeedUpdateReturnedView (wrapperUpdateEntry sha) link) (j : Fin 64) :
    (wrapperUpdated sha).mem.read (sha.regs.get .rsp - 264#64 + BitVec.ofNat 64 j.val) =
      (wrapperUpdateEntry sha).mem.read (sha.regs.get .rsp - 264#64 + BitVec.ofNat 64 j.val) := by
  rw [show (wrapperUpdated sha).mem = _ from returned.memory]
  apply updateCopied_keepsRead data front
  · rw [savedBase, entry.stack, BitVec.sub_sub, BitVec.sub_eq_add_neg (sha.regs.get .rsp) 264#64,
      BitVec.sub_eq_add_neg (sha.regs.get .rsp) (272#64 + 48#64), BitVec.add_assoc, delta]
    exact (show ∀ j : Fin 64, 48 ≤ ((-264#64) + BitVec.ofNat 64 j.val - (-320#64)).toNat by decide +kernel) j
  · rw [entry.ctx, delta]
    exact (show ∀ j : Fin 64, 8 ≤ (BitVec.ofNat 64 j.val - 64#64).toNat by decide +kernel) j
  · rw [entry.ctx, delta]
    exact (show ∀ j : Fin 64, 32 ≤ (BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) j

set_option maxRecDepth 8192 in
theorem finalEntry_initializedWord {base auth sha link} (admit : SeedWrapperInitMemory base auth sha)
    (ref : SeedInitReferenceRead base sha) (entry : WrapperUpdateEntryView base sha)
    (data : SeedUpdateData (wrapperUpdateEntry sha))
    (front : SHAUpdateCopyFront (base + 176#64) auth (wrapperUpdateEntry sha))
    (returned : SeedUpdateReturnedView (wrapperUpdateEntry sha) link)
    (dispatch : SeedWrapperFinalDispatch base auth sha) (i : Fin 8) :
    (wrapperFinalEntry sha).mem.readSize .q ((wrapperFinalEntry sha).regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) =
      outputWord (wrapperInitEntry sha) i.val := by
  rw [dispatch.ctx, ← initWriteWord admit ref i]
  apply Mem.readN_congr
  intro k fits
  change k < 8 at fits
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let j : Fin 64 := ⟨8 * i.val + k, by have := i.isLt; omega⟩
  change (wrapperFinalEntry sha).mem.read (sha.regs.get .rsp - 264#64 + BitVec.ofNat 64 j.val) =
    (wrapperInitialized sha).mem.read (sha.regs.get .rsp - 264#64 + BitVec.ofNat 64 j.val)
  have call : (wrapperFinalEntry sha).mem.read (sha.regs.get .rsp - 264#64 + BitVec.ofNat 64 j.val) =
      (wrapperUpdated sha).mem.read (sha.regs.get .rsp - 264#64 + BitVec.ofNat 64 j.val) := by
    rw [seedWrapper_finalEntryMemory dispatch returned.live, dispatch.stack]
    apply store64_outside
    rw [BitVec.sub_eq_add_neg (sha.regs.get .rsp) 264#64, BitVec.sub_eq_add_neg (sha.regs.get .rsp) 272#64,
      BitVec.add_assoc, delta]
    exact (show ∀ j : Fin 64, 8 ≤ ((-264#64) + BitVec.ofNat 64 j.val - (-272#64)).toNat by decide +kernel) j
  exact call.trans ((updateReturned_keepsInit entry data front returned j).trans (updateEntry_keepsInit sha entry j))

end Crypto.Ed25519.PublicKey.X86_64
