import Proofs.Ed25519PublicKey.X86SHAFinalReturnAdmission
import Proofs.Ed25519PublicKey.X86SHACompressorRegisters
import Proofs.Ed25519PublicKey.X86SHAHashAtCompression

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state callerStack)
open Crypto.HMACSHA256.X86_64 (direct_call savedBase frame_saved_memory frame_saved_outside store64_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.X86_64 (byteView_read)

private theorem offset_delta (p a b : Val) : p + a - (p + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a = a + p := BitVec.add_comm _ _
    _ = ((a - b) + b) + p := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

private theorem layout (p : Val) (a b : Val) : p - a - b = p + (-a + -b) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem finalFrameDistance (sp off : Val) (i : Fin 56) :
    (sp - 48#64 + BitVec.ofNat 64 i.val - (sp + off)).toNat =
      ((-48#64) + BitVec.ofNat 64 i.val - off).toNat := by
  rw [BitVec.sub_eq_add_neg sp 48#64, BitVec.add_assoc, offset_delta]

set_option maxRecDepth 8192 in
theorem finalCall_keepsOutside {base auth s seed} (entry : CallerSHAZeroPad base auth s seed)
    (dispatch : SHAFinalCompressorDispatch base auth s) (p : Val)
    (markApart : p ≠ s.regs.get .rdi + 104#64)
    (padApart : 128 ≤ (p - (s.regs.get .rdi + 72#64)).toNat)
    (highApart : 8 ≤ (p - (s.regs.get .rdi + 72#64 + 112#64)).toNat)
    (lowApart : 8 ≤ (p - (s.regs.get .rdi + 72#64 + 120#64)).toNat)
    (linkApart : 8 ≤ (p - (s.regs.get .rsp - 64#64)).toNat) :
    (finalBlockEntry s).mem.read p = (finalSaved s).mem.read p := by
  have pushed := caller_enter_execution s 8#64 4 entry.marker.before.live
  have savedCtx : (finalSaved s).regs.get .rdi = s.regs.get .rdi := by
    rw [show finalSaved s = _ from pushed, (entered_caller_state s _ _).2.2.1]
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have mark : (finalMarked s).mem.read p = (finalSaved s).mem.read p := by
    rw [entry.view.mem, savedCtx]
    exact Mem.read_write_ne _ _ _ _ markApart
  have padding : (finalPadded s).mem.read p = (finalMarked s).mem.read p := by
    refine (zeroFinished_effect (finalMarked s) entry.zeroes.input).2.2 p (.inr ?_)
    rw [entry.view.buffer, savedCtx]
    exact padApart
  have length := finalLength_keepsOutside entry p highApart lowApart
  have call : (finalBlockEntry s).mem.read p = (finalLength s).mem.read p := by
    rw [show finalBlockEntry s = _ from direct_call (finalCallSite s) 116#64 dispatch.call.live dispatch.call.canonical]
    change ((finalCallSite s).mem.writeSize .q ((finalCallSite s).regs.get .rsp - 8#64)
      ((finalCallSite s).rip + 5#64)).read p = _
    rw [show (finalCallSite s).mem = _ from (shaCompressorArgs_effect (finalLength s) length.1).memory,
      dispatch.stack, BitVec.sub_sub]
    exact store64_outside _ _ _ _ linkApart
  exact call.trans (length.2.trans (padding.trans mark))

private theorem finalCall_keepsFrame {base auth s seed} (entry : CallerSHAZeroPad base auth s seed)
    (dispatch : SHAFinalCompressorDispatch base auth s)
    (ctx : s.regs.get .rdi = s.regs.get .rsp + 8#64) (i : Fin 56) :
    (finalBlockEntry s).mem.read (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
      (finalSaved s).mem.read (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) := by
  let p := s.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val
  have dist (off : Val) : (p - (s.regs.get .rsp + off)).toNat =
      ((-48#64) + BitVec.ofNat 64 i.val - off).toNat := finalFrameDistance _ _ i
  apply finalCall_keepsOutside entry dispatch p
  · rw [ctx, BitVec.add_assoc]
    intro eq
    have h : (p - (s.regs.get .rsp + 112#64)).toNat =
        ((s.regs.get .rsp + 112#64) - (s.regs.get .rsp + 112#64)).toNat :=
      congrArg (fun a : Val => (a - (s.regs.get .rsp + 112#64)).toNat) eq
    rw [dist, BitVec.sub_self] at h
    exact (show ∀ i : Fin 56, ((-48#64) + BitVec.ofNat 64 i.val - 112#64).toNat ≠ (0#64).toNat by decide +kernel) i h
  · rw [ctx, BitVec.add_assoc, dist]
    exact (show ∀ i : Fin 56, 128 ≤ ((-48#64) + BitVec.ofNat 64 i.val - 80#64).toNat by decide +kernel) i
  · rw [ctx, BitVec.add_assoc, BitVec.add_assoc, dist]
    exact (show ∀ i : Fin 56, 8 ≤ ((-48#64) + BitVec.ofNat 64 i.val - 192#64).toNat by decide +kernel) i
  · rw [ctx, BitVec.add_assoc, BitVec.add_assoc, dist]
    exact (show ∀ i : Fin 56, 8 ≤ ((-48#64) + BitVec.ofNat 64 i.val - 200#64).toNat by decide +kernel) i
  · rw [BitVec.sub_eq_add_neg (s.regs.get .rsp) 64#64, dist]
    exact (show ∀ i : Fin 56, 8 ≤ ((-48#64) + BitVec.ofNat 64 i.val - (-64#64)).toNat by decide +kernel) i

set_option maxRecDepth 8192 in
private theorem compressor_keepsFinalFrame {base auth s}
    (dispatch : SHAFinalCompressorDispatch base auth s) (inv : OneBlockData (finalBlockEntry s))
    (ctx : s.regs.get .rdi = s.regs.get .rsp + 8#64)
    (stack : (finalBlockEntry s).regs.get .rsp = s.regs.get .rsp - 64#64) (i : Fin 56) :
    (finalCompressed s).mem.read (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
      (finalBlockEntry s).mem.read (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) := by
  let block := finalBlockEntry s
  let ready := blockPrepared block
  let p := s.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val
  have entered : BlockEntryView block ready := blockPrepared_effect block inv.count inv.live
  have saved : savedBase block = s.regs.get .rsp + (-112#64) := by rw [savedBase, stack, layout]; rfl
  have frame : ready.regs.get .rsp = s.regs.get .rsp + (-760#64) := by
    rw [entered.stack, callerStack, stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have counter : frameCount ready = s.regs.get .rsp + (-120#64) := by
    rw [frameCount, frame, BitVec.add_assoc]
    rfl
  have hash : hashAddress ready = s.regs.get .rsp + 8#64 :=
    entered.hash.trans (dispatch.context.trans ctx)
  change (blockReturned block).mem.read p = block.mem.read p
  apply blockReturned_keepsByte block inv p
  · rw [saved, finalFrameDistance]
    exact (show ∀ i : Fin 56, 48 ≤ ((-48#64) + BitVec.ofNat 64 i.val - (-112#64)).toNat by decide +kernel) i
  · rw [frame, finalFrameDistance]
    exact (show ∀ i : Fin 56, 640 ≤ ((-48#64) + BitVec.ofNat 64 i.val - (-760#64)).toNat by decide +kernel) i
  · rw [hash, finalFrameDistance]
    exact (show ∀ i : Fin 56, 64 ≤ ((-48#64) + BitVec.ofNat 64 i.val - 8#64).toNat by decide +kernel) i
  · rw [counter, finalFrameDistance]
    exact (show ∀ i : Fin 56, 8 ≤ ((-48#64) + BitVec.ofNat 64 i.val - (-120#64)).toNat by decide +kernel) i

theorem finalDigest_keepsFinalFrame {base auth s seed} (entry : CallerSHAZeroPad base auth s seed)
    (dispatch : SHAFinalCompressorDispatch base auth s) (inv : OneBlockData (finalBlockEntry s))
    (ctx : s.regs.get .rdi = s.regs.get .rsp + 8#64)
    (stack : (finalBlockEntry s).regs.get .rsp = s.regs.get .rsp - 64#64)
    (live : (finalCompressed s).ms = none)
    (dst : (finalCompressed s).regs.get .rbp = s.regs.get .rsp + 408#64)
    (apart : ∀ i j : Fin 8, 64 ≤
      (digestAddress (finalCompressed s) i.val + BitVec.ofNat 64 j.val - (finalCompressed s).regs.get .rbp).toNat)
    (i : Fin 56) :
    (finalDigestStored s).mem.read (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
      (finalSaved s).mem.read (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) := by
  let p := s.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val
  have effect := finalEmit_effect (finalCompressed s) live apart
  have output : (finalDigestStored s).mem.read p = (finalCompressed s).mem.read p := by
    rw [← byteView_read, ← byteView_read, show Crypto.X86_64.byteView (finalDigestStored s).mem = _ from effect.memory]
    apply read8_of_cell
    apply writeWords_outside
    rw [dst, finalFrameDistance]
    exact (show ∀ i : Fin 56, 64 ≤ ((-48#64) + BitVec.ofNat 64 i.val - 408#64).toNat by decide +kernel) i
  exact output.trans ((compressor_keepsFinalFrame dispatch inv ctx stack i).trans (finalCall_keepsFrame entry dispatch ctx i))

end Crypto.Ed25519.PublicKey.X86_64
