import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Update.X86FreshShort
import Proofs.SHA512Update.X86Direct
import Proofs.SHA512Update.ARM64RefillReference

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Update (pending chain count tail updateByteList ethLibChain seeded_chain_agrees
  pending_remainder)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller (tailReturned tailCopied RepairedUpdatePath)
open Crypto.SHA512Update.ARM64 (readInput read_chain_word StateMatches short_reference_chain short_reference_tail)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ChaCha20 (readBytes)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem CallerMemory.fresh_short_update {base rights s message extent}
    (caller : CallerMemory base rights s message extent)
    (empty : updateCountWord s &&& 127#64 = 0#64) (short : updateLengthWord s >>> 7 = 0#64)
    (fit : (readInput (byteView s.mem) (s.regs.get .rdi)).count.toNat + message.bytes.size < 2^64) :
    let ctx := s.regs.get .rdi
    let input := readInput (byteView s.mem) ctx
    let n := (updateLengthWord s).toNat
    let out := tailReturned (afterGate s) n
    UpdatePath (base - 176#64) rights s out ∧ ReturnResult s (tailCopied (afterGate s) n) out ∧
      StateMatches (byteView out.mem) ctx (updateByteList input message fit).2 ∧
      (readInput (byteView out.mem) ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.read p = s.mem.read p) := by
  let ctx := s.regs.get .rdi
  let input := readInput (byteView s.mem) ctx
  let n := (updateLengthWord s).toNat
  let out := tailReturned (afterGate s) n
  obtain ⟨path, abi, stored, bytes, stable⟩ := caller.fresh_short_bytes empty short
  have old : input.count = updateCountWord s := by
    change (byteView s.mem).read64 (s.regs.get .rdi + 64#64) = _
    exact (byteView_read64 _ _).symm
  have newCount : (readInput (byteView out.mem) ctx).count = count input message.bytes.data := by
    change (byteView out.mem).read64 (s.regs.get .rdi + 64#64) = _
    rw [← byteView_read64, stored, count, old, caller.lengthWord]
    rfl
  have none : input.tail.toArray.size = 0 := by
    rw [Vector.size_toArray, old, ← Crypto.Reference.SHA512Digest.tailCount, empty]
    rfl
  have nLen : n = message.bytes.size := caller.payload_count
  have small : n < 128 := (caller.fresh_short_tail empty short).small
  have shortInput : (pending input message.bytes.data).size < 128 := by
    rw [pending, Array.size_append, none, Nat.zero_add]
    change message.bytes.size < 128
    exact nLen ▸ small
  have pendingEq : pending input message.bytes.data = message.bytes.data := by
    have e := Array.eq_empty_iff_size_eq_zero.mpr none
    simp only [pending, e, Array.empty_append]
  let dst := regionSlice (contextRegion s) 72 n
  have df : 72 + n ≤ (contextRegion s).bytes := by change 72 + n ≤ 200; omega
  have dv := regionSlice_valid _ _ _ caller.contextValid df
  have dstGap (p : Val) (h : ¬ dst.Contains p) : n ≤ (p - (ctx + 72#64)).toNat :=
    caller_outside_delta _ dv p h
  have digest : (readInput (byteView out.mem) ctx).chain = chain input message.bytes.data := by
    rw [short_reference_chain input message.bytes.data shortInput]
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i hi
    let word : Fin 8 := ⟨i, hi⟩
    change (readInput (byteView out.mem) ctx).chain.words.get word = (readInput (byteView s.mem) ctx).chain.words.get word
    rw [read_chain_word, read_chain_word, ← byteView_read64, ← byteView_read64]
    apply read_qword
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    let off := 8 * word.val + j.val
    let p := ctx + BitVec.ofNat 64 off
    let hash := regionSlice (contextRegion s) 0 64
    let countField := regionSlice (contextRegion s) 64 8
    have hf : 0 + 64 ≤ (contextRegion s).bytes := by change 64 ≤ 200; decide
    have cf : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
    have lt : off < 64 := by dsimp [off]; have := word.isLt; have := j.isLt; omega
    have seen : hash.Contains p := by
      have h := caller_region_contains_offset hash (regionSlice_valid _ _ _ caller.contextValid hf) off lt
      rw [show hash.base = ctx from BitVec.add_zero _] at h
      exact h
    have inCtx := regionSlice_inside _ _ _ caller.contextValid hf p seen
    have ctxGap : 8 ≤ (p - (ctx + 64#64)).toNat :=
      caller_outside_delta countField (regionSlice_valid _ _ _ caller.contextValid cf) p
        (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 0 + 64 ≤ 64) cf p ⟨seen, h⟩)
    exact stable p (caller.save_away p (fun h => caller.contextFrame p ⟨inCtx, h⟩)) ctxGap
      (dstGap p (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 0 + 64 ≤ 72) df p ⟨seen, h⟩))
  have remainder : (count input message.bytes.data).toNat % 128 = n := by
    rw [← pending_remainder input message.bytes.data fit, pendingEq]
    change message.bytes.size % 128 = n
    rw [← nLen, Nat.mod_eq_of_lt small]
  have residual : (readInput (byteView out.mem) ctx).tail.toArray = (tail input message.bytes.data fit).toArray := by
    rw [short_reference_tail input message.bytes.data fit shortInput, pendingEq]
    apply Array.ext
    · rw [Vector.size_toArray, show (readInput (byteView out.mem) ctx).count = _ from newCount, remainder]
      exact nLen
    · intro i hlo href
      have idx : i < n := by rw [nLen]; exact href
      have got := bytes ⟨i, idx⟩
      apply UInt8.toBitVec_inj.mp
      change ((readBytes (byteView out.mem) (ctx + 72#64)
        ((readInput (byteView out.mem) ctx).count.toNat % 128)).toArray[i]'hlo).toBitVec = _
      simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
      rw [got, caller.offsetWord, BitVec.add_assoc, ← BitVec.ofNat_add]
      have original := caller.encoded.bytes ⟨i, href⟩
      rw [byteView_read] at original
      change _ = message.bytes[i]!.toBitVec at original
      rw [original, getElem!_pos message.bytes _ href]
      rfl
  have repaired : RepairedUpdatePath ((base - 176#64) + 176#64) rights s out := by
    rw [BitVec.sub_add_cancel]
    exact path
  exact ⟨update_linked repaired, abi, ⟨digest, newCount, residual⟩,
    digest.trans (seeded_chain_agrees _ _).symm, fun p h => stable p
      (caller.save_away p (fun hit => h (.inr hit))) (caller.count_away p (fun hit => h (.inl hit)))
      (dstGap p (fun hit => h (.inl (regionSlice_inside _ _ _ caller.contextValid df p hit))))⟩

end Crypto.SHA512Update.X86_64
