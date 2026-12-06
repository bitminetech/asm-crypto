import Proofs.SHA512OneShot.ARM64CallerFinalSite

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (messageBlocks tailCount)
open Crypto.SHA512Block.ARM64 (finalSaved finalArgs_effect seedFrame_enter SeedRoutine seedCopyTest_effect)
open Crypto.ARM64.Imported (address_delta canRead_write64 canWrite_write64)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_word writeWords_outside writeWords_canRead writeWords_canWrite read64_eq_of_cells)

private theorem finalStarted_mem {base : Word} (call : Invocation base) :
    (callerFinalizeStarted call.view call.message).mem = frameMem (callerFinalizeEntry call.view call.message) 96#64 :=
  (finalArgs_effect (finalSaved _)).memory.trans (seedFrame_enter .finalize _ (callerFinalizeSite call).frame).memory

private theorem callerUpdateBody_mem {base : Word} (call : Invocation base) :
    let f := call.blockFront
    let blocks := messageBlocks call.message.bytes.data
    let n := (f.readReg64 .x21).toNat % 128
    (callerUpdateBody call.view call.message).mem = (copyPrefix (updateTailEntry blocks f) n).mem :=
  (seedCopyTest_effect _).memory

theorem finalStarted_keepsRead {base : Word} (call : Invocation base) (p : Word) (bytes : Nat)
    (original : call.view.mem.canRead p bytes = true) :
    (callerFinalizeStarted call.view call.message).mem.canRead p bytes = true := by
  let f := call.blockFront
  let blocks := messageBlocks call.message.bytes.data
  let n := (f.readReg64 .x21).toNat % 128
  have site := callerFinalizeSite call
  have front := callerUpdateFront call
  obtain ⟨_, before⟩ := front.path
  have count := updateFront_effect _ _ front.ready
  have copied := copyPrefix_effect (updateTailEntry blocks f) n (updateCopyGrants f blocks (callerUpdateData call)) n (by omega)
  rw [finalStarted_mem, frameMem]
  apply writeWords_canRead
  rw [site.entryMemory, callerUpdateBody_mem]
  exact copied.read p bytes (callerTail_keepsReadable call p bytes (by
    rw [show f.mem = _ from count.memory]
    exact canRead_write64 _ _ _ _ _ (before.keepsReadable p bytes original)))

theorem finalStarted_keepsWrite {base : Word} (call : Invocation base) (p : Word) (bytes : Nat)
    (original : call.view.mem.canWrite p bytes = true) :
    (callerFinalizeStarted call.view call.message).mem.canWrite p bytes = true := by
  let f := call.blockFront
  let blocks := messageBlocks call.message.bytes.data
  let n := (f.readReg64 .x21).toNat % 128
  have site := callerFinalizeSite call
  have front := callerUpdateFront call
  obtain ⟨_, before⟩ := front.path
  have count := updateFront_effect _ _ front.ready
  have copied := copyPrefix_effect (updateTailEntry blocks f) n (updateCopyGrants f blocks (callerUpdateData call)) n (by omega)
  rw [finalStarted_mem, frameMem, writeWords_canWrite, site.entryMemory, callerUpdateBody_mem, copied.write]
  apply callerTail_keepsWritable call
  rw [show f.mem = _ from count.memory, canWrite_write64]
  exact before.keepsWritable p bytes original

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem finalStarted_keepsCell {base : Word} (call : Invocation base) (p : Word)
    (outside : 96 ≤ (p - ((callerFinalizeEntry call.view call.message).sp - 96#64)).toNat) :
    (callerFinalizeStarted call.view call.message).mem.cells p = (callerUpdateBody call.view call.message).mem.cells p := by
  rw [finalStarted_mem, frameMem]
  exact (writeWords_outside _ _ _ 12 _ outside).trans
    (congrArg (fun m => m.cells p) (callerFinalizeSite call).entryMemory)

private theorem contextAddr (sp : Word) (off : Nat) :
    sp - 304#64 + BitVec.ofNat 64 off = sp - 1040#64 + BitVec.ofNat 64 (736 + off) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have relation : sp - 304#64 = sp - 1040#64 + 736#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [relation]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem callerPadInput {base : Word} (call : Invocation base) :
    PadInput (callerFinalizeStarted call.view call.message) (BitVec.ofNat 64 call.message.bytes.size) := by
  let s := call.view
  let f := call.blockFront
  let out := callerFinalizeStarted s call.message
  let blocks := messageBlocks call.message.bytes.data
  let count := BitVec.ofNat 64 call.message.bytes.size
  let root := call.memory.frame.base
  let ctx := s.sp - 304#64
  let n := (f.readReg64 .x21).toNat % 128
  have front := callerBlockSite call
  have site := callerFinalizeSite call
  have prior := callerUpdateFront call
  have write := updateFront_effect _ _ prior.ready
  have copied := updateBody_result f blocks (callerUpdateData call)
  have pair (off : Nat) : ctx + BitVec.ofNat 64 off = root + BitVec.ofNat 64 (736 + off) := contextAddr _ _
  have readyCount : (callerUpdateBody s call.message).mem.read64 (ctx + 64#64) = count := by
    have fm : f.mem = (Crypto.SHA512Block.ARM64.updateSaved (Crypto.SHA512Block.ARM64.wrapperUpdateEntry s)).mem.write64
        (ctx + 64#64) count := write.memory.trans (by rw [prior.context])
    have stored : f.mem.read64 (ctx + 64#64) = count := by
      rw [fm]
      have word := writeWords_word (Crypto.SHA512Block.ARM64.updateSaved (Crypto.SHA512Block.ARM64.wrapperUpdateEntry s)).mem (ctx + 64#64) (fun _ => count) 1 0 (by decide) (by decide)
      simpa only [writeWords, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] using word
    rw [← stored]
    apply read64_eq_of_cells
    intro j
    let p := ctx + 64#64 + BitVec.ofNat 64 j.val
    have loc : p = root + BitVec.ofNat 64 (800 + j.val) := by
      unfold p
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add, pair]
      rw [← Nat.add_assoc]
    have work : f.sp - 640#64 = root := by rw [show f.sp = _ from front.stack, BitVec.sub_sub]; rfl
    have small : n ≤ 128 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
    have gap : 128 ≤ (p - (ctx + 72#64)).toNat := by
      unfold p
      rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm ctx, BitVec.add_sub_cancel]
      exact (show ∀ j : Fin 8, 128 ≤ (64#64 + BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) j
    have hash : 64 ≤ (p - ctx).toNat := by
      unfold p
      rw [BitVec.add_assoc, address_delta]
      exact (show ∀ j : Fin 8, 64 ≤ (64#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) j
    exact copied.outside p (fun _ => by rw [work, loc, address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := j.isLt; omega)]; omega)
      (by rw [show f.readReg64 .x19 = ctx from front.context]; exact hash)
      (by rw [show f.readReg64 .x19 = ctx from front.context]; exact small.trans gap)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change out.mem.read64 (out.readReg64 .x19 + 64#64) = count
    rw [show out.readReg64 .x19 = ctx from site.context, ← readyCount]
    apply read64_eq_of_cells
    intro j
    apply finalStarted_keepsCell call
    rw [(callerFinalizeSite call).entryStack, BitVec.sub_sub, show 304#64 + 96#64 = 400#64 from rfl]
    have address : ctx + 64#64 + BitVec.ofNat 64 j.val =
        s.sp - 400#64 + BitVec.ofNat 64 (160 + j.val) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      congr 1
      unfold ctx
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [address, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  · rw [show out.readReg64 .x19 = ctx from site.context, ← show BitVec.ofNat 64 64 = 64#64 from rfl, pair]
    exact finalStarted_keepsRead call _ _ (call.spanRead _ call.caller.memory.frameValid
      (fun _ h => .inr (.inr (.inl h))) 800 8 (by change 800 + 8 ≤ 1040; decide))
  · have small : (count &&& 127#64).toNat < 128 := by
      rw [tailCount]
      exact Nat.mod_lt _ (by decide)
    let i := (count &&& 127#64).toNat
    have fitted : BitVec.ofNat 64 i = (count &&& 127#64) := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [show out.readReg64 .x21 = ctx + 72#64 from site.buffer,
      ← fitted, BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl,
      ← BitVec.ofNat_add, pair]
    apply finalStarted_keepsWrite call
    exact call.spanWrite call.memory.frame call.caller.memory.frameValid (fun _ h => .inr h)
      (736 + (72 + i)) 1 (by change 736 + (72 + i) + 1 ≤ 1040; change i < 128 at small; omega)
  · intro i _ bound
    rw [show out.readReg64 .x21 = ctx + 72#64 from site.buffer,
      BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add, pair]
    apply finalStarted_keepsWrite call
    exact call.spanWrite call.memory.frame call.caller.memory.frameValid (fun _ h => .inr h)
      (736 + (72 + i)) 1 (by change 736 + (72 + i) + 1 ≤ 1040; omega)

end Crypto.SHA512OneShot.ARM64
