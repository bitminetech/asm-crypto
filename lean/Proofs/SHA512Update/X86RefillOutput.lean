import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Update.X86RefillReference

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Update (pending chain count tail updateByteList ethLibChain seeded_chain_agrees
  pending_remainder refillSize refillBlockCount tail_from_payload payload_remainder)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller (tailCopied tailReturned)
open Crypto.SHA512Update.ARM64 (readInput read_chain_word StateMatches)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.ChaCha20 (readBytes)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem CallerMemory.full_refill_output {base rights s message extent stage}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat)
    (fit : (readInput (byteView s.mem) (s.regs.get .rdi)).count.toNat + message.bytes.size < 2^64)
    (closed : RefillEnd base rights s stage message (refillCount s + refillDirectBytes s))
    (hash : (readInput (byteView stage.mem) (s.regs.get .rdi)).chain =
      chain (readInput (byteView s.mem) (s.regs.get .rdi)) message.bytes.data) :
    let ctx := s.regs.get .rdi
    let input := readInput (byteView s.mem) ctx
    let out := tailReturned stage (refillResidual s)
    UpdatePath (base - 176#64) rights s out ∧ ReturnResult s (tailCopied stage (refillResidual s)) out ∧
      StateMatches (byteView out.mem) ctx (updateByteList input message fit).2 ∧
      (readInput (byteView out.mem) ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.read p = s.mem.read p) := by
  let ctx := s.regs.get .rdi
  let input := readInput (byteView s.mem) ctx
  let n := refillResidual s
  let k := refillCount s
  let start := k + refillDirectBytes s
  let out := tailReturned stage n
  let dst := regionSlice (contextRegion s) 72 n
  let hashRegion := regionSlice (contextRegion s) 0 64
  let countField := regionSlice (contextRegion s) 64 8
  let changed := regionSlice (frameRegion s) 8 712
  have bufferFit : 72 + 128 ≤ (contextRegion s).bytes := by change 200 ≤ 200; decide
  obtain ⟨refillSizeEq, first⟩ := caller.reference_refill_counts active enough
  have short : n < 128 := Nat.mod_lt _ (by decide)
  have df : 72 + n ≤ (contextRegion s).bytes := by change 72 + n ≤ 200; omega
  have hf : 0 + 64 ≤ (contextRegion s).bytes := by change 64 ≤ 200; decide
  have cf : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
  have ff : 8 + 712 ≤ (frameRegion s).bytes := by change 720 ≤ 768; decide
  have dstGap (p : Val) (h : ¬ dst.Contains p) : n ≤ (p - (ctx + 72#64)).toNat :=
    caller_outside_delta dst (regionSlice_valid _ _ _ caller.contextValid df) p h
  have stable (p : Val) (noCtx : ¬ (contextRegion s).Contains p) (noFrame : ¬ (frameRegion s).Contains p) :
      stage.mem.read p = s.mem.read p :=
    (closed.preserves p (fun h => noCtx (caller.buffer_region_inside h))
      (fun h => noFrame (regionSlice_inside _ _ _ caller.frameValid ff p h))
      (fun h => noCtx (regionSlice_inside _ _ _ caller.contextValid hf p h))).trans
      (described_bytes caller.opening p (caller.save_away p noFrame) (caller.count_away p noCtx))
  have digest : (readInput (byteView out.mem) ctx).chain = chain input message.bytes.data := by
    change (readInput (byteView stage.mem) ctx).chain = _ at hash
    rw [← hash]
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i hi
    let w : Fin 8 := ⟨i, hi⟩
    change (readInput (byteView out.mem) ctx).chain.words.get w = (readInput (byteView stage.mem) ctx).chain.words.get w
    rw [read_chain_word, read_chain_word, ← byteView_read64, ← byteView_read64]
    apply read_qword
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    let p := ctx + BitVec.ofNat 64 (8 * w.val + j.val)
    have seen : hashRegion.Contains p := by
      have h := caller_region_contains_offset hashRegion (regionSlice_valid _ _ _ caller.contextValid hf) (8 * w.val + j.val)
        (by change 8 * w.val + j.val < 64; have := w.isLt; have := j.isLt; omega)
      rw [show hashRegion.base = ctx from BitVec.add_zero _] at h
      exact h
    exact closed.frame p (dstGap p (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid
      (by decide : 0 + 64 ≤ 72) df p ⟨seen, h⟩))
  have stored : (described s).mem.readSize .q (ctx + 64#64) = updateCountWord s + updateLengthWord s := by
    rw [(described_replays caller.opening).2.memory, Crypto.X86_64.read64_write64]
  have newCount : (readInput (byteView out.mem) ctx).count = count input message.bytes.data := by
    have right : count input message.bytes.data = (described s).mem.readSize .q (ctx + 64#64) := by
      change count (readInput (byteView s.mem) (s.regs.get .rdi)) _ = _
      rw [stored, count, input_count, caller.lengthWord]
      rfl
    change (byteView out.mem).read64 (ctx + 64#64) = _
    rw [← byteView_read64, right]
    apply read_qword
    intro j
    let p := ctx + 64#64 + BitVec.ofNat 64 j.val
    have seen : countField.Contains p :=
      caller_region_contains_offset _ (regionSlice_valid _ _ _ caller.contextValid cf) j.val j.isLt
    have inCtx := regionSlice_inside _ _ _ caller.contextValid cf p seen
    exact (closed.frame p (dstGap p (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid
      (by decide : 64 + 8 ≤ 72) df p ⟨seen, h⟩))).trans
      (closed.preserves p
        (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 64 + 8 ≤ 72)
          bufferFit p ⟨seen, h⟩)
        (fun h => caller.contextFrame p ⟨inCtx, regionSlice_inside _ _ _ caller.frameValid ff p h⟩)
        (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 0 + 64 ≤ 64) cf p ⟨h, seen⟩))
  have available : refillBlockCount input message.bytes.data = 1 ∨ input.tail.toArray.size = 0 := .inl first
  have rem : (count input message.bytes.data).toNat % 128 = n := by
    rw [← pending_remainder input message.bytes.data fit, payload_remainder input message.bytes.data available, refillSizeEq]
    change (message.bytes.size - refillCount s) % 128 = (refillRemaining s).toNat % 128
    rw [refillRemaining_nat, caller.payload_count]
  have startEq : refillSize input message.bytes.data +
      128 * ((message.bytes.data.size - refillSize input message.bytes.data) / 128) = start := by
    rw [refillSizeEq]
    change refillCount s + 128 * ((message.bytes.size - refillCount s) / 128) = _
    rw [show start = refillCount s + refillDirectBytes s from rfl, refillDirectBytes, refillDirectCount_nat,
      refillRemaining_nat, caller.payload_count]
  have total : start + n = message.bytes.size := (refillLength_partition s).trans caller.payload_count
  have residual : (readInput (byteView out.mem) ctx).tail.toArray = (tail input message.bytes.data fit).toArray := by
    apply Array.ext
    · rw [Vector.size_toArray, Vector.size_toArray, show (readInput (byteView out.mem) ctx).count = _ from newCount]
    · intro i hlo href
      apply UInt8.toBitVec_inj.mp
      have idx : i < n := by rwa [Vector.size_toArray, rem] at href
      have bound : start + i < message.bytes.size := by omega
      let p := s.regs.get .rsi + BitVec.ofNat 64 (message.offset + (start + i))
      have inside := caller.descriptor_byte _ bound
      have preserved := stable p (fun h => caller.contextDescriptor p ⟨h, inside⟩)
        (fun h => caller.frameDescriptor p ⟨h, inside⟩)
      have original := caller.encoded.bytes ⟨start + i, bound⟩
      rw [byteView_read] at original
      change s.mem.read p = message.bytes[start + i]!.toBitVec at original
      change ((readBytes (byteView out.mem) (ctx + 72#64)
        ((readInput (byteView out.mem) ctx).count.toNat % 128)).toArray[i]'hlo).toBitVec = _
      simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
      have copy := closed.copied ⟨i, idx⟩
      have addr : s.regs.get .rsi + BitVec.ofNat 64 (message.offset + start) + BitVec.ofNat 64 i = p := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      rw [addr] at copy
      rw [copy, preserved, original]
      let ix : Fin ((count input message.bytes.data).toNat % 128) := ⟨i, by rwa [rem]⟩
      have exactTail := tail_from_payload input message.bytes.data fit available ix
      rw [startEq] at exactTail
      change _ = ((tail input message.bytes.data fit)[i]'ix.isLt).toBitVec
      rw [exactTail, getElem!_pos message.bytes.data _ bound, getElem!_pos message.bytes _ bound]
      rfl
  refine ⟨closed.path, closed.abi, ⟨digest, newCount, residual⟩, digest.trans (seeded_chain_agrees _ _).symm, ?_⟩
  intro p no
  have noCtx : ¬ (contextRegion s).Contains p := fun h => no (.inl h)
  have noFrame : ¬ (frameRegion s).Contains p := fun h => no (.inr h)
  exact (closed.frame p (dstGap p (fun h => noCtx (regionSlice_inside _ _ _ caller.contextValid df p h)))).trans
    (stable p noCtx noFrame)

end Crypto.SHA512Update.X86_64
