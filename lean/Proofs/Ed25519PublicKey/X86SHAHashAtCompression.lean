import Proofs.Ed25519PublicKey.X86SHAInitialHash

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state callerStack)
open Crypto.HMACSHA256.X86_64 (direct_call frame_saved_memory frame_saved_outside store64_outside)
open Crypto.Reference.SHA512Block (initial compress seedBlock)
open Crypto.SHA512.X86_64 (outputWord)

private theorem shiftDiff (p a b : Val) : p + a - (p + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a = a + p := BitVec.add_comm _ _
    _ = ((a - b) + b) + p := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

private theorem hashThroughMark {base auth s seed} (entry : CallerSHAZeroPad base auth s seed)
    (ctx : s.regs.get .rdi = s.regs.get .rsp + 8#64) (i : Fin 64) :
    (finalPadded s).mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) =
      s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) := by
  let sp := s.regs.get .rsp
  let p := s.regs.get .rdi + BitVec.ofNat 64 i.val
  have save := caller_enter_execution s 8#64 4 entry.marker.before.live
  have savedCtx : (finalSaved s).regs.get .rdi = s.regs.get .rdi := by
    rw [show finalSaved s = _ from save, (entered_caller_state s 8#64 4).2.2.1]
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have offset (off : Val) : (p - (s.regs.get .rdi + off)).toNat =
      (BitVec.ofNat 64 i.val - off).toNat := by
    change (s.regs.get .rdi + BitVec.ofNat 64 i.val - (s.regs.get .rdi + off)).toNat = _
    rw [shiftDiff]
  have gap : 128 ≤ (p - (finalMarked s).regs.get .r12).toNat := by
    rw [entry.view.buffer, savedCtx, offset]
    exact (show ∀ j : Fin 64, 128 ≤ (BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) i
  have zero := (zeroFinished_effect (finalMarked s) entry.zeroes.input).2.2 p (.inr gap)
  have marker : (finalMarked s).mem.read p = (finalSaved s).mem.read p := by
    rw [entry.view.mem, savedCtx]
    apply Mem.read_write_ne
    intro eq
    have h := congrArg (fun a : Val => (a - (s.regs.get .rdi + 104#64)).toNat) eq
    change (p - (s.regs.get .rdi + 104#64)).toNat =
      ((s.regs.get .rdi + 104#64) - (s.regs.get .rdi + 104#64)).toNat at h
    rw [offset, BitVec.sub_self] at h
    exact (show ∀ j : Fin 64, (BitVec.ofNat 64 j.val - 104#64).toNat ≠ (0#64).toNat by decide +kernel) i h
  have saved : (finalSaved s).mem.read p = s.mem.read p := by
    rw [show finalSaved s = _ from save, (entered_caller_state s 8#64 4).2.2.2, ← frame_saved_memory .entry s]
    apply frame_saved_outside
    change 48 ≤ (s.regs.get .rdi + BitVec.ofNat 64 i.val - (sp - 48#64)).toNat
    rw [ctx, BitVec.sub_eq_add_neg sp, BitVec.add_assoc sp, shiftDiff]
    exact (show ∀ j : Fin 64, 48 ≤ (8#64 + BitVec.ofNat 64 j.val - (-48#64)).toNat by decide +kernel) i
  exact zero.trans (marker.trans saved)

set_option maxRecDepth 8192 in
theorem finalLength_keepsOutside {base auth s seed} (entry : CallerSHAZeroPad base auth s seed)
    (p : Val)
    (left : 8 ≤ (p - (s.regs.get .rdi + 72#64 + 112#64)).toNat)
    (right : 8 ≤ (p - (s.regs.get .rdi + 72#64 + 120#64)).toNat) :
    (finalLength s).ms = none ∧ (finalLength s).mem.read p = (finalPadded s).mem.read p := by
  let cleared := finalPadded s
  let skipped := finalSkipped s
  have cursor := seedSHAFinalPaddingExit entry
  have target : canonical (cleared.rip + 50#64) = true := by
    rw [show cleared.rip = _ from cursor.pc, BitVec.add_assoc]
    exact (cursor.code.code 109 (by decide +kernel)).1
  have guard := shaFinalBlockGuard_effect cleared cursor.live cursor.count target
  have regs (r : GPR) (ne : GPR.rcx ≠ r) :
      skipped.regs.get r = (finalMarked s).regs.get r := by
    rw [show skipped.regs = _ from guard.registers, Regs.get_set_ne _ _ _ _ ne]
    exact zeroFinished_keepsReg _ entry.zeroes.input r (Ne.symm ne)
  have count : skipped.mem.readSize .q (skipped.regs.get .rbx + 64#64) = 32#64 := by
    rw [show skipped.mem = _ from guard.memory, show skipped.regs = _ from guard.registers,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbx)]
    exact cursor.count
  have save := caller_enter_execution s 8#64 4 entry.marker.before.live
  have savedCtx : (finalSaved s).regs.get .rdi = s.regs.get .rdi := by
    rw [show finalSaved s = _ from save, (entered_caller_state s 8#64 4).2.2.1]
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have buffer : skipped.regs.get .r12 = s.regs.get .rdi + 72#64 :=
    (regs _ (by decide)).trans (entry.view.buffer.trans (congrArg (· + 72#64) savedCtx))
  have shape : finalLength s = finalLengthDone skipped := by
    unfold finalLength finalLengthDone finalLengthReady run
    rw [← List.foldl_append]
    rfl
  have bits := finalLengthRead_effect skipped guard.live count
  have stores := finalLengthStore_effect (finalLengthReady skipped) bits.live
  refine ⟨(congrArg Cpu.ms shape).trans stores.live, ?_⟩
  change (finalLength s).mem.read p = _
  rw [shape, finalLength_memory skipped guard.live count, show skipped.mem = _ from guard.memory, buffer]
  rw [store64_outside _ _ _ _ right, store64_outside _ _ _ _ left]

private theorem hashThroughLength {base auth s seed} (entry : CallerSHAZeroPad base auth s seed)
    (i : Fin 64) :
    (finalLength s).ms = none ∧
    (finalLength s).mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) =
      (finalPadded s).mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) := by
  let p := s.regs.get .rdi + BitVec.ofNat 64 i.val
  have gap (off : Val) :
      (p - (s.regs.get .rdi + 72#64 + off)).toNat = (BitVec.ofNat 64 i.val - (72#64 + off)).toNat := by
    change (s.regs.get .rdi + BitVec.ofNat 64 i.val - (s.regs.get .rdi + 72#64 + off)).toNat = _
    rw [BitVec.add_assoc (s.regs.get .rdi) 72#64 off, shiftDiff]
  apply finalLength_keepsOutside entry p
  · rw [gap]
    exact (show ∀ j : Fin 64, 8 ≤ (BitVec.ofNat 64 j.val - (72#64 + 112#64)).toNat by decide +kernel) i
  · rw [gap]
    exact (show ∀ j : Fin 64, 8 ≤ (BitVec.ofNat 64 j.val - (72#64 + 120#64)).toNat by decide +kernel) i

private theorem preparedHashByte {final : Cpu} (entry : CallerSHAZeroPad base auth final seed)
    (dispatch : SHAFinalCompressorDispatch base auth final)
    (ctx : final.regs.get .rdi = final.regs.get .rsp + 8#64)
    (stack : (finalBlockEntry final).regs.get .rsp = final.regs.get .rsp - 64#64)
    (i : Fin 64) :
    (blockPrepared (finalBlockEntry final)).mem.read
      (final.regs.get .rdi + BitVec.ofNat 64 i.val) = final.mem.read (final.regs.get .rdi + BitVec.ofNat 64 i.val) := by
  let block := finalBlockEntry final
  let p := final.regs.get .rdi + BitVec.ofNat 64 i.val
  have tail := hashThroughLength entry i
  have args := shaCompressorArgs_effect (finalLength final) tail.1
  have gap (off : Val) :
      (p - (final.regs.get .rsp + off)).toNat = (8#64 + BitVec.ofNat 64 i.val - off).toNat := by
    change (final.regs.get .rdi + BitVec.ofNat 64 i.val - (final.regs.get .rsp + off)).toNat = _
    rw [ctx, BitVec.add_assoc, shiftDiff]
  have fromCall : block.mem.read p = (finalLength final).mem.read p := by
    rw [show block = _ from direct_call (finalCallSite final) 116#64 dispatch.call.live dispatch.call.canonical]
    change ((finalCallSite final).mem.writeSize .q ((finalCallSite final).regs.get .rsp - 8#64)
      ((finalCallSite final).rip + 5#64)).read p = _
    rw [show (finalCallSite final).mem = _ from args.memory, dispatch.stack, BitVec.sub_sub]
    apply store64_outside
    change 8 ≤ (p - (final.regs.get .rsp - 64#64)).toNat
    rw [BitVec.sub_eq_add_neg (final.regs.get .rsp) 64#64, gap]
    exact (show ∀ i : Fin 64, 8 ≤ (8#64 + BitVec.ofNat 64 i.val - (-64#64)).toNat by decide +kernel) i
  have prep : (blockPrepared block).mem.read p = block.mem.read p := by
    rw [(blockPrepared_effect block dispatch.blocks dispatch.live).memory]
    have count : callerStack block 648#64 + 640#64 = final.regs.get .rsp + (-120#64) := by
      rw [callerStack, show block.regs.get .rsp = _ from stack]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [count, store64_outside]
    · rw [← frame_saved_memory .entry block]
      apply frame_saved_outside
      change 48 ≤ (p - (block.regs.get .rsp - 48#64)).toNat
      rw [show block.regs.get .rsp = _ from stack, BitVec.sub_sub]
      change 48 ≤ (p - (final.regs.get .rsp - 112#64)).toNat
      rw [BitVec.sub_eq_add_neg (final.regs.get .rsp) 112#64, gap]
      exact (show ∀ i : Fin 64, 48 ≤ (8#64 + BitVec.ofNat 64 i.val - (-112#64)).toNat by decide +kernel) i
    · rw [gap]
      exact (show ∀ i : Fin 64, 8 ≤ (8#64 + BitVec.ofNat 64 i.val - (-120#64)).toNat by decide +kernel) i
  exact prep.trans (fromCall.trans (tail.2.trans (hashThroughMark entry ctx i)))

private theorem stateFromHashWords (s : Cpu) (read : ∀ i : Fin 8, s.mem.readSize .q
    (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) = initial.words.get i) : inputHash s = initial := by
  unfold inputHash
  change Crypto.Reference.SHA512Block.State.mk _ _ _ _ _ _ _ _ =
    Crypto.Reference.SHA512Block.State.mk _ _ _ _ _ _ _ _
  rw [Crypto.Reference.SHA512Block.State.mk.injEq]
  exact ⟨read ⟨0, by decide⟩, read ⟨1, by decide⟩, read ⟨2, by decide⟩, read ⟨3, by decide⟩,
    read ⟨4, by decide⟩, read ⟨5, by decide⟩, read ⟨6, by decide⟩, read ⟨7, by decide⟩⟩

theorem preparedSHA_initialHash {base auth final seed} (entry : CallerSHAZeroPad base auth final seed)
    (dispatch : SHAFinalCompressorDispatch base auth final)
    (ctx : final.regs.get .rdi = final.regs.get .rsp + 8#64)
    (stack : (finalBlockEntry final).regs.get .rsp = final.regs.get .rsp - 64#64)
    (initialWords : ∀ i : Fin 8, final.mem.readSize .q (final.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) =
      initial.words.get i) :
    inputHash (blockPrepared (finalBlockEntry final)) = initial := by
  have arg := (blockPrepared_effect (finalBlockEntry final) dispatch.blocks dispatch.live).hash.trans dispatch.context
  have read (i : Fin 8) : (blockPrepared (finalBlockEntry final)).mem.readSize .q
      ((blockPrepared (finalBlockEntry final)).regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) = initial.words.get i := by
    rw [arg, ← initialWords i]
    apply Mem.readN_congr
    intro j small
    change j < 8 at small
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact preparedHashByte entry dispatch ctx stack ⟨8 * i.val + j, by have := i.isLt; omega⟩
  exact stateFromHashWords _ read

theorem preparedSHA_compressedSeed {windows base auth root final seed}
    (run : CallerSHAOneBlock windows base auth root final)
    (message : initialBlock (blockPrepared (finalBlockEntry final)) = seedBlock seed)
    (iv : inputHash (blockPrepared (finalBlockEntry final)) = initial)
    (i : Fin 8) :
    (blockReturned (finalBlockEntry final)).mem.readSize .q
      (digestWordAddress (blockPrepared (finalBlockEntry final)) i.val) =
      (compress (seedBlock seed) initial).words.get i := by
  rw [← message, ← iv]
  exact (oneBlock_result (finalBlockEntry final) run.link.data).digest i

end Crypto.Ed25519.PublicKey.X86_64
