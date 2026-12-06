import Proofs.Ed25519PublicKey.X86SHAPaddedMessage
import Proofs.Ed25519PublicKey.X86CallerSHAOneBlock
import Proofs.SHA512Block.Endian

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state)
open Crypto.SHA512Block (paddedSeed seedBlock_bytes blockFromBytes wellOrderedBytes)
open Crypto.SHA512Block.X86_64
open Crypto.Reference.SHA512Block (seedBlock)
open Crypto.HMACSHA256.X86_64 (direct_call frame_saved_memory frame_saved_outside store64_outside)
open Crypto.X86_64 (byteView byteView_read)

private theorem offsetDiff (p a b : Val) : p + a - (p + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a = a + p := BitVec.add_comm _ _
    _ = ((a - b) + b) + p := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

private theorem paddedSite_stable (s : Cpu) (base : Val) (i : Fin 128)
    (dispatch : SHAFinalCompressorDispatch base auth s)
    (lengthLive : (finalLength s).ms = none)
    (buffer : (finalLength s).regs.get .r12 = s.regs.get .rsp + 80#64) :
    (finalBlockEntry s).mem.read (s.regs.get .rsp + 80#64 + BitVec.ofNat 64 i.val) =
      (finalLength s).mem.read ((finalLength s).regs.get .r12 + BitVec.ofNat 64 i.val) := by
  have bytes := (shaCompressorArgs_effect (finalLength s) lengthLive).memory
  rw [show finalBlockEntry s = _ from direct_call (finalCallSite s) 116#64 dispatch.call.live dispatch.call.canonical]
  change ((finalCallSite s).mem.writeSize .q ((finalCallSite s).regs.get .rsp - 8#64)
    ((finalCallSite s).rip + 5#64)).read _ = _
  rw [show (finalCallSite s).mem = _ from bytes, buffer, dispatch.stack, BitVec.sub_sub]
  apply store64_outside
  rw [BitVec.sub_eq_add_neg (s.regs.get .rsp), BitVec.add_assoc (s.regs.get .rsp), offsetDiff]
  exact (show ∀ i : Fin 128, 8 ≤ (80#64 + BitVec.ofNat 64 i.val - (-64#64)).toNat by decide +kernel) i

private theorem preparedMessage_stable (s : Cpu) (one : s.regs.get .rdx = 1#64) (live : s.ms = none)
    (i : Fin 128) :
    (blockPrepared s).mem.read (s.regs.get .rsp + 144#64 + BitVec.ofNat 64 i.val) =
      s.mem.read (s.regs.get .rsp + 144#64 + BitVec.ofNat 64 i.val) := by
  rw [(blockPrepared_effect s one live).memory, Crypto.Poly1305.X86_64.callerStack]
  rw [show s.regs.get .rsp - 48#64 - 648#64 + 640#64 = s.regs.get .rsp + (-56#64) from by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl]
  rw [store64_outside]
  · rw [← frame_saved_memory .entry s]
    apply frame_saved_outside
    change 48 ≤ (s.regs.get .rsp + 144#64 + BitVec.ofNat 64 i.val - (s.regs.get .rsp - 48#64)).toNat
    rw [BitVec.sub_eq_add_neg (s.regs.get .rsp), BitVec.add_assoc (s.regs.get .rsp), offsetDiff]
    exact (show ∀ i : Fin 128, 48 ≤ (144#64 + BitVec.ofNat 64 i.val - (-48#64)).toNat by decide +kernel) i
  · rw [BitVec.add_assoc (s.regs.get .rsp), offsetDiff]
    exact (show ∀ i : Fin 128, 8 ≤ (144#64 + BitVec.ofNat 64 i.val - (-56#64)).toNat by decide +kernel) i

private theorem finalLengthReadyRegisters {base auth final seed}
    (entry : CallerSHAZeroPad base auth final seed) :
    (finalLength final).ms = none ∧
      (finalLength final).regs.get .r12 = final.regs.get .rdi + 72#64 := by
  let cleared := finalPadded final
  let skipped := finalSkipped final
  have cursor := seedSHAFinalPaddingExit entry
  have target : canonical (cleared.rip + 50#64) = true := by
    rw [show cleared.rip = _ from cursor.pc, BitVec.add_assoc]
    exact (cursor.code.code 109 (by decide +kernel)).1
  have guard := shaFinalBlockGuard_effect cleared cursor.live cursor.count target
  have count : skipped.mem.readSize .q (skipped.regs.get .rbx + 64#64) = 32#64 := by
    rw [show skipped.mem = _ from guard.memory, show skipped.regs = _ from guard.registers,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbx)]
    exact cursor.count
  have args : (finalSaved final).regs.get .rdi = final.regs.get .rdi := by
    rw [show finalSaved final = _ from caller_enter_execution final 8#64 4 entry.marker.before.live,
      (entered_caller_state final 8#64 4).2.2.1]
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have shape : finalLength final = finalLengthDone skipped := by
    unfold finalLength finalLengthDone finalLengthReady run
    rw [← List.foldl_append]
    rfl
  have countRead := finalLengthRead_effect skipped guard.live count
  have bitsWrite := finalLengthStore_effect (finalLengthReady skipped) countRead.live
  constructor
  · rw [shape]
    exact bitsWrite.live
  · rw [shape, finalLength_keepsReg skipped guard.live count .r12 (by decide) (by decide),
      show skipped.regs = _ from guard.registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r12)]
    exact (zeroFinished_keepsReg (finalMarked final) entry.zeroes.input .r12 (by decide)).trans
      (entry.view.buffer.trans (congrArg (· + 72#64) args))

theorem preparedSHA_seedBytes {base auth final seed} (entry : CallerSHAZeroPad base auth final seed)
    (dispatch : SHAFinalCompressorDispatch base auth final)
    (lengthLive : (finalLength final).ms = none)
    (buffer : (finalLength final).regs.get .r12 = final.regs.get .rsp + 80#64)
    (source : (finalBlockEntry final).regs.get .rsi = final.regs.get .rsp + 80#64)
    (stack : (finalBlockEntry final).regs.get .rsp = final.regs.get .rsp - 64#64) (i : Fin 128) :
    (blockPrepared (finalBlockEntry final)).mem.read
      ((blockPrepared (finalBlockEntry final)).regs.get .rsi + BitVec.ofNat 64 i.val) = (paddedSeed seed)[i.val].toBitVec := by
  have prepSource := (blockPrepared_effect (finalBlockEntry final) dispatch.blocks dispatch.live).source
  rw [prepSource, source]
  have view : (finalBlockEntry final).regs.get .rsp + 144#64 = final.regs.get .rsp + 80#64 := by
    rw [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [← view, preparedMessage_stable _ dispatch.blocks dispatch.live, view,
    paddedSite_stable final base i dispatch lengthLive buffer]
  exact finalLength_paddedSeed entry i

set_option maxRecDepth 8192 in
theorem preparedSHA_seedBlock (s : Cpu) (seed : Vector UInt8 32)
    (bytes : ∀ i : Fin 128, s.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) =
      (paddedSeed seed)[i.val].toBitVec) :
    initialBlock s = seedBlock seed := by
  rw [← seedBlock_bytes]
  apply Vector.ext
  intro i fit
  simp only [initialBlock, blockFromBytes, Vector.getElem_ofFn, initialWords, wellOrderedBytes]
  congr 2
  apply List.map_congr_left
  intro j hj
  have jfit := List.mem_range.mp hj
  have atByte : 8 * i + j < 128 := by omega
  rw [Crypto.SHA512Block.RISCV64.wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  -- The byte-view stores the same octet as the native memory.
  change UInt8.ofBitVec ((byteView s.mem).read8 _) = (paddedSeed seed)[8 * i + j]!
  rw [byteView_read, bytes ⟨_, atByte⟩, getElem!_pos (paddedSeed seed) _ atByte]

theorem preparedSHA_seedBlock_fromDispatch {base auth final seed}
    (entry : CallerSHAZeroPad base auth final seed)
    (dispatch : SHAFinalCompressorDispatch base auth final)
    (ctx : final.regs.get .rdi = final.regs.get .rsp + 8#64)
    (stack : (finalBlockEntry final).regs.get .rsp = final.regs.get .rsp - 64#64) :
    initialBlock (blockPrepared (finalBlockEntry final)) = seedBlock seed := by
  obtain ⟨live, buffer⟩ := finalLengthReadyRegisters entry
  have adr : final.regs.get .rdi + 72#64 = final.regs.get .rsp + 80#64 := by
    rw [ctx, BitVec.add_assoc]
    rfl
  exact preparedSHA_seedBlock _ seed (preparedSHA_seedBytes entry dispatch live (buffer.trans adr)
    (dispatch.buffer.trans adr) stack)

end Crypto.Ed25519.PublicKey.X86_64
