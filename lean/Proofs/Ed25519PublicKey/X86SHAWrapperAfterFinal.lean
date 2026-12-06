import Proofs.Ed25519PublicKey.X86CallerSHAFinalReturn

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_memory frame_saved_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.X86_64 (byteView_read)
open Crypto.ARM64.Imported (read8_of_cell)

private theorem offsetDifference (p a b : Val) : p + a - (p + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a = a + p := BitVec.add_comm _ _
    _ = ((a - b) + b) + p := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

private theorem segmentGap (sp off : Val) (i : Fin 432) :
    (sp + 224#64 + BitVec.ofNat 64 i.val - (sp + off)).toNat =
      (224#64 + BitVec.ofNat 64 i.val - off).toNat := by
  rw [BitVec.add_assoc, offsetDifference]

private theorem markerApart (sp : Val) (i : Fin 432) :
    sp + 224#64 + BitVec.ofNat 64 i.val ≠ sp + 112#64 := by
  intro eq
  rw [BitVec.add_assoc sp, BitVec.add_right_inj] at eq
  exact (show ∀ i : Fin 432, 224#64 + BitVec.ofNat 64 i.val ≠ 112#64 by decide +kernel) i eq

set_option maxRecDepth 8192 in
private theorem finalEntryToBlock_wrapperFrame {base auth final seed}
    (ready : CallerSHAZeroPad base auth final seed)
    (dispatch : SHAFinalCompressorDispatch base auth final)
    (ctx : final.regs.get .rdi = final.regs.get .rsp + 8#64)
    (i : Fin 432) :
    (finalBlockEntry final).mem.read (final.regs.get .rsp + 224#64 + BitVec.ofNat 64 i.val) =
      final.mem.read (final.regs.get .rsp + 224#64 + BitVec.ofNat 64 i.val) := by
  let sp := final.regs.get .rsp
  let p := sp + 224#64 + BitVec.ofNat 64 i.val
  have padded (off : Val) : (p - (sp + off)).toNat =
      (224#64 + BitVec.ofNat 64 i.val - off).toNat := segmentGap sp off i
  have fromCall : (finalBlockEntry final).mem.read p = (finalSaved final).mem.read p := by
    apply finalCall_keepsOutside ready dispatch p
    · rw [ctx, BitVec.add_assoc]
      exact markerApart sp i
    · rw [ctx, BitVec.add_assoc]
      change 128 ≤ (p - (sp + 80#64)).toNat
      rw [padded]
      exact (show ∀ i : Fin 432, 128 ≤ (224#64 + BitVec.ofNat 64 i.val - 80#64).toNat by decide +kernel) i
    · rw [ctx, BitVec.add_assoc, BitVec.add_assoc]
      change 8 ≤ (p - (sp + 192#64)).toNat
      rw [padded]
      exact (show ∀ i : Fin 432, 8 ≤ (224#64 + BitVec.ofNat 64 i.val - 192#64).toNat by decide +kernel) i
    · rw [ctx, BitVec.add_assoc, BitVec.add_assoc]
      change 8 ≤ (p - (sp + 200#64)).toNat
      rw [padded]
      exact (show ∀ i : Fin 432, 8 ≤ (224#64 + BitVec.ofNat 64 i.val - 200#64).toNat by decide +kernel) i
    · change 8 ≤ (p - (sp - 64#64)).toNat
      rw [BitVec.sub_eq_add_neg sp 64#64, padded]
      exact (show ∀ i : Fin 432, 8 ≤ (224#64 + BitVec.ofNat 64 i.val - (-64#64)).toNat by decide +kernel) i
  have saved : (finalSaved final).mem.read p = final.mem.read p := by
    rw [show finalSaved final = _ from caller_enter_execution final 8#64 4 ready.marker.before.live,
      (entered_caller_state final 8#64 4).2.2.2, ← frame_saved_memory .entry final]
    apply frame_saved_outside
    change 48 ≤ (p - (sp - 48#64)).toNat
    rw [BitVec.sub_eq_add_neg sp 48#64, padded]
    exact (show ∀ i : Fin 432, 48 ≤ (224#64 + BitVec.ofNat 64 i.val - (-48#64)).toNat by decide +kernel) i
  exact fromCall.trans saved

set_option maxRecDepth 8192 in
private theorem blockKeepsWrapperFrame {base auth final}
    (dispatch : SHAFinalCompressorDispatch base auth final) (data : OneBlockData (finalBlockEntry final))
    (ctx : final.regs.get .rdi = final.regs.get .rsp + 8#64)
    (callStack : (finalBlockEntry final).regs.get .rsp = final.regs.get .rsp - 64#64)
    (i : Fin 432) :
    (finalCompressed final).mem.read (final.regs.get .rsp + 224#64 + BitVec.ofNat 64 i.val) =
      (finalBlockEntry final).mem.read (final.regs.get .rsp + 224#64 + BitVec.ofNat 64 i.val) := by
  let block := finalBlockEntry final
  let p := final.regs.get .rsp + 224#64 + BitVec.ofNat 64 i.val
  let prepared := blockPrepared block
  have info : BlockEntryView block prepared := blockPrepared_effect block data.count data.live
  have saved : savedBase block = final.regs.get .rsp + (-112#64) := by
    rw [savedBase, callStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have floor : prepared.regs.get .rsp = final.regs.get .rsp + (-760#64) := by
    rw [info.stack, callerStack, callStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have count : frameCount prepared = final.regs.get .rsp + (-120#64) := by
    rw [frameCount, floor, BitVec.add_assoc]
    rfl
  have hash : hashAddress prepared = final.regs.get .rsp + 8#64 :=
    info.hash.trans (dispatch.context.trans ctx)
  change (blockReturned block).mem.read p = block.mem.read p
  apply blockReturned_keepsByte block data p
  · rw [saved, segmentGap]
    exact (show ∀ i : Fin 432, 48 ≤ (224#64 + BitVec.ofNat 64 i.val - (-112#64)).toNat by decide +kernel) i
  · rw [floor, segmentGap]
    exact (show ∀ i : Fin 432, 640 ≤ (224#64 + BitVec.ofNat 64 i.val - (-760#64)).toNat by decide +kernel) i
  · rw [hash, segmentGap]
    exact (show ∀ i : Fin 432, 64 ≤ (224#64 + BitVec.ofNat 64 i.val - 8#64).toNat by decide +kernel) i
  · rw [count, segmentGap]
    exact (show ∀ i : Fin 432, 8 ≤ (224#64 + BitVec.ofNat 64 i.val - (-120#64)).toNat by decide +kernel) i

set_option maxRecDepth 8192 in
theorem finalDigest_keepsCallerCells {base auth final seed}
    (ready : CallerSHAZeroPad base auth final seed)
    (dispatch : SHAFinalCompressorDispatch base auth final) (data : OneBlockData (finalBlockEntry final))
    (ctx : final.regs.get .rdi = final.regs.get .rsp + 8#64)
    (callStack : (finalBlockEntry final).regs.get .rsp = final.regs.get .rsp - 64#64)
    (live : (finalCompressed final).ms = none)
    (dest : (finalCompressed final).regs.get .rbp = final.regs.get .rsp + 408#64)
    (disjoint : ∀ i j : Fin 8, 64 ≤
      (digestAddress (finalCompressed final) i.val + BitVec.ofNat 64 j.val - (finalCompressed final).regs.get .rbp).toNat)
    (i : Fin 432) (outside : i.val < 184 ∨ 248 ≤ i.val) :
    (finalDigestStored final).mem.read (final.regs.get .rsp + 224#64 + BitVec.ofNat 64 i.val) =
      final.mem.read (final.regs.get .rsp + 224#64 + BitVec.ofNat 64 i.val) := by
  let p := final.regs.get .rsp + 224#64 + BitVec.ofNat 64 i.val
  have stage := finalEmit_effect (finalCompressed final) live disjoint
  have held : (finalDigestStored final).mem.read p = (finalCompressed final).mem.read p := by
    rw [← byteView_read, ← byteView_read, show Crypto.X86_64.byteView (finalDigestStored final).mem = _ from stage.memory]
    apply read8_of_cell
    apply writeWords_outside
    rw [dest, segmentGap]
    exact (show ∀ i : Fin 432, i.val < 184 ∨ 248 ≤ i.val →
      64 ≤ (224#64 + BitVec.ofNat 64 i.val - 408#64).toNat by decide +kernel) i outside
  exact held.trans ((blockKeepsWrapperFrame dispatch data ctx callStack i).trans
    (finalEntryToBlock_wrapperFrame ready dispatch ctx i))

theorem finalDigest_keepsWrapperFrame {base auth final seed}
    (ready : CallerSHAZeroPad base auth final seed)
    (dispatch : SHAFinalCompressorDispatch base auth final) (data : OneBlockData (finalBlockEntry final))
    (ctx : final.regs.get .rdi = final.regs.get .rsp + 8#64)
    (callStack : (finalBlockEntry final).regs.get .rsp = final.regs.get .rsp - 64#64)
    (live : (finalCompressed final).ms = none)
    (dest : (finalCompressed final).regs.get .rbp = final.regs.get .rsp + 408#64)
    (disjoint : ∀ i j : Fin 8, 64 ≤
      (digestAddress (finalCompressed final) i.val + BitVec.ofNat 64 j.val - (finalCompressed final).regs.get .rbp).toNat)
    (i : Fin 184) :
    (finalDigestStored final).mem.read (final.regs.get .rsp + 224#64 + BitVec.ofNat 64 i.val) =
      final.mem.read (final.regs.get .rsp + 224#64 + BitVec.ofNat 64 i.val) :=
  finalDigest_keepsCallerCells ready dispatch data ctx callStack live dest disjoint
    ⟨i.val, by have := i.isLt; omega⟩ (Or.inl i.isLt)

end Crypto.Ed25519.PublicKey.X86_64
