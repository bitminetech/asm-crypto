import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Update.X86SnapshotReference

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Update (segmentBytes readBlocks_segmentBytes pending chain count tail updateByteList
  ethLibChain seeded_chain_agrees pending_remainder)
open Crypto.Reference.SHA512Blocks (readBlocks compressBlocks)
open Crypto.SHA512Blocks.X86_64 (snapshot argumentBlocks)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller (tailCopied tailReturned)
open Crypto.SHA512Update.ARM64 (readInput read_chain_word StateMatches)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.ChaCha20 (readBytes)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem CallerMemory.fresh_direct_chain {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (g : FreshDirect base rights s) :
    let ctx := s.regs.get .rdi
    let stage := freshBlockEnd s
    (readInput (byteView stage.mem) ctx).chain =
      compressBlocks (readInput (byteView s.mem) ctx).chain (readBlocks message.bytes.data (message.bytes.size / 128)) := by
  let ctx := s.regs.get .rdi
  let c := freshCore s
  let q := freshBlockCount s
  let stage := freshBlockEnd s
  let hash := regionSlice (contextRegion s) 0 64
  let countField := regionSlice (contextRegion s) 64 8
  have hf : 0 + 64 ≤ (contextRegion s).bytes := by change 64 ≤ 200; decide
  have cf : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
  have sf : 704 + 16 ≤ (frameRegion s).bytes := by change 720 ≤ 768; decide
  have seed : inputHash c = (readInput (byteView s.mem) ctx).chain := by
    apply inputHash_of_context (g.admitted.entered.context.trans g.context)
    intro j hj
    let p := ctx + BitVec.ofNat 64 j
    have inside : hash.Contains p := by
      have h := caller_region_contains_offset hash (regionSlice_valid _ _ _ caller.contextValid hf) _ hj
      rw [show hash.base = ctx from BitVec.add_zero _] at h
      exact h
    have inContext := regionSlice_inside _ _ _ caller.contextValid hf p inside
    have offFrame : ¬ (frameRegion s).Contains p := fun h => caller.contextFrame p ⟨inContext, h⟩
    have before := caller.direct_stage_preserved g.admitted g.stack p
      (fun h => offFrame (regionSlice_inside _ _ _ caller.frameValid sf p h))
    rw [g.beforeMemory] at before
    exact before.trans (described_bytes caller.opening p (caller.save_away p offFrame)
      (caller_outside_delta countField (regionSlice_valid _ _ _ caller.contextValid cf) p
        (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 0 + 64 ≤ 64) cf p ⟨inside, h⟩)))
  have qNat : q.toNat = message.bytes.size / 128 := by rw [freshBlockCount_nat, caller.payload_count]
  have fit : 0 + 128 * q.toNat ≤ message.bytes.size := by rw [qNat]; omega
  have src : c.regs.get .rsi = s.regs.get .rsi + BitVec.ofNat 64 (message.offset + 0) := by
    rw [show c.regs.get .rsi = _ from g.admitted.entered.source, g.source, caller.offsetWord, Nat.add_zero]
  have inputBytes := caller.snapshot_payload src fit (fun p inDesc => by
    have offFrame : ¬ (frameRegion s).Contains p := fun h => caller.frameDescriptor p ⟨h, inDesc⟩
    have offContext : ¬ (contextRegion s).Contains p := fun h => caller.contextDescriptor p ⟨h, inDesc⟩
    have before := caller.direct_stage_preserved g.admitted g.stack p
      (fun h => offFrame (regionSlice_inside _ _ _ caller.frameValid sf p h))
    rw [g.beforeMemory] at before
    exact before.trans (described_bytes caller.opening p (caller.save_away p offFrame) (caller.count_away p offContext)))
  have material : argumentBlocks (snapshot c q) = readBlocks message.bytes.data (message.bytes.size / 128) := by
    change readBlocks ((snapshot c q).data.toArray) q.toNat = _
    rw [inputBytes]
    calc
      _ = readBlocks message.bytes.data q.toNat := by
        simpa only [Nat.zero_add, readBlocks] using readBlocks_segmentBytes message.bytes.data 0 q.toNat
      _ = _ := congrArg _ qNat
  have result := g.admitted.place.core.result
  rw [g.count] at result
  have got := compression_chain result (g.admitted.entered.context.trans g.context)
  change (readInput (byteView stage.mem) ctx).chain = compressBlocks (inputHash c) (argumentBlocks (snapshot c q)) at got
  change (readInput (byteView stage.mem) ctx).chain = _
  rw [got, seed, material]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem CallerMemory.fresh_direct_update {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (empty : updateCountWord s &&& 127#64 = 0#64)
    (nonzero : freshBlockCount s ≠ 0#64)
    (fit : (readInput (byteView s.mem) (s.regs.get .rdi)).count.toNat + message.bytes.size < 2^64) :
    let ctx := s.regs.get .rdi
    let input := readInput (byteView s.mem) ctx
    let stage := freshBlockEnd s
    let out := tailReturned stage (freshResidual s)
    UpdatePath (base - 176#64) rights s out ∧ ReturnResult s (tailCopied stage (freshResidual s)) out ∧
      StateMatches (byteView out.mem) ctx (updateByteList input message fit).2 ∧
      (readInput (byteView out.mem) ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.read p = s.mem.read p) := by
  let ctx := s.regs.get .rdi
  let input := readInput (byteView s.mem) ctx
  let stage := freshBlockEnd s
  let n := freshResidual s
  let out := tailReturned stage n
  let dst := regionSlice (contextRegion s) 72 n
  let hash := regionSlice (contextRegion s) 0 64
  let countField := regionSlice (contextRegion s) 64 8
  have g := caller.fresh_direct_plan empty nonzero
  obtain ⟨path, abi, _, bytes, stable⟩ := caller.fresh_direct_bytes empty nonzero
  have short : n < 128 := Nat.mod_lt _ (by decide)
  have df : 72 + n ≤ (contextRegion s).bytes := by change 72 + n ≤ 200; omega
  have hf : 0 + 64 ≤ (contextRegion s).bytes := by change 64 ≤ 200; decide
  have cf : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
  have ff : 8 + 712 ≤ (frameRegion s).bytes := by change 720 ≤ 768; decide
  have dstGap (p : Val) (h : ¬ dst.Contains p) : n ≤ (p - (ctx + 72#64)).toNat :=
    caller_outside_delta dst (regionSlice_valid _ _ _ caller.contextValid df) p h
  have old : input.count = updateCountWord s := (byteView_read64 _ _).symm
  have tailEmpty : input.tail.toArray.size = 0 := by
    rw [Vector.size_toArray, old, ← Crypto.Reference.SHA512Digest.tailCount, empty]
    rfl
  have pendingEq : pending input message.bytes.data = message.bytes.data := by
    simp only [pending, Array.eq_empty_iff_size_eq_zero.mpr tailEmpty, Array.empty_append]
  have digest : (readInput (byteView out.mem) ctx).chain = chain input message.bytes.data := by
    have before := caller.fresh_direct_chain g
    unfold chain
    rw [pendingEq]
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i hi
    let w : Fin 8 := ⟨i, hi⟩
    change (readInput (byteView out.mem) ctx).chain.words.get w =
      (compressBlocks input.chain (readBlocks message.bytes.data (message.bytes.size / 128))).words.get w
    rw [← before, read_chain_word, read_chain_word, ← byteView_read64, ← byteView_read64]
    apply read_qword
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    let p := ctx + BitVec.ofNat 64 (8 * w.val + j.val)
    have seen : hash.Contains p := by
      have h := caller_region_contains_offset hash (regionSlice_valid _ _ _ caller.contextValid hf) (8 * w.val + j.val)
        (by change 8 * w.val + j.val < 64; have := w.isLt; have := j.isLt; omega)
      rw [show hash.base = ctx from BitVec.add_zero _] at h
      exact h
    exact stable p (dstGap p (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid
      (by decide : 0 + 64 ≤ 72) df p ⟨seen, h⟩))
  have stored : (described s).mem.readSize .q (ctx + 64#64) = updateCountWord s + updateLengthWord s := by
    rw [(described_replays caller.opening).2.memory, Crypto.X86_64.read64_write64]
  have newCount : (readInput (byteView out.mem) ctx).count = count input message.bytes.data := by
    have right : count input message.bytes.data = (described s).mem.readSize .q (ctx + 64#64) := by
      rw [stored, count, old, caller.lengthWord]
      rfl
    change (byteView out.mem).read64 (ctx + 64#64) = _
    rw [← byteView_read64, right]
    apply read_qword
    intro j
    let p := ctx + 64#64 + BitVec.ofNat 64 j.val
    have seen : countField.Contains p :=
      caller_region_contains_offset _ (regionSlice_valid _ _ _ caller.contextValid cf) j.val j.isLt
    have inCtx := regionSlice_inside _ _ _ caller.contextValid cf p seen
    exact (stable p (dstGap p (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid
      (by decide : 64 + 8 ≤ 72) df p ⟨seen, h⟩))).trans
      (caller.fresh_block_end_preserved g p (fun h =>
        caller.contextFrame p ⟨inCtx, regionSlice_inside _ _ _ caller.frameValid ff p h⟩)
        (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 0 + 64 ≤ 64) cf p ⟨h, seen⟩))
  have rem : (count input message.bytes.data).toNat % 128 = n := by
    rw [← pending_remainder input message.bytes.data fit, pendingEq]
    change message.bytes.size % 128 = _
    change message.bytes.size % 128 = (updateLengthWord s).toNat % 128
    rw [caller.payload_count]
  have taken : freshBlockBytes s = 128 * (message.bytes.size / 128) := by
    rw [freshBlockBytes, freshBlockCount_nat, caller.payload_count]
  have residual : (readInput (byteView out.mem) ctx).tail.toArray = (tail input message.bytes.data fit).toArray := by
    apply Array.ext
    · rw [Vector.size_toArray, Vector.size_toArray, show (readInput (byteView out.mem) ctx).count = _ from newCount]
    · intro i hlo href
      apply UInt8.toBitVec_inj.mp
      have idx : i < n := by rwa [Vector.size_toArray, rem] at href
      have bound : freshBlockBytes s + i < message.bytes.size := by
        have total := freshBlockBytes_tail s
        rw [caller.payload_count] at total
        omega
      have loc : s.regs.get .rsi + updateOffsetWord s + BitVec.ofNat 64 (freshBlockBytes s) + BitVec.ofNat 64 i =
        s.regs.get .rsi + BitVec.ofNat 64 (message.offset + (freshBlockBytes s + i)) := by
        rw [caller.offsetWord, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      let p := s.regs.get .rsi + BitVec.ofNat 64 (message.offset + (freshBlockBytes s + i))
      have inside := caller.descriptor_byte _ bound
      have outsideFrame : ¬ (frameRegion s).Contains p := fun h => caller.frameDescriptor p ⟨h, inside⟩
      have outsideContext : ¬ (contextRegion s).Contains p := fun h => caller.contextDescriptor p ⟨h, inside⟩
      have preserved := (caller.fresh_block_end_preserved g p
        (fun h => outsideFrame (regionSlice_inside _ _ _ caller.frameValid ff p h))
        (fun h => outsideContext (regionSlice_inside _ _ _ caller.contextValid hf p h))).trans
        (described_bytes caller.opening p (caller.save_away p outsideFrame) (caller.count_away p outsideContext))
      have original := caller.encoded.bytes ⟨freshBlockBytes s + i, bound⟩
      rw [byteView_read] at original
      change s.mem.read p = message.bytes[freshBlockBytes s + i]!.toBitVec at original
      change ((readBytes (byteView out.mem) (ctx + 72#64)
        ((readInput (byteView out.mem) ctx).count.toNat % 128)).toArray[i]'hlo).toBitVec = _
      simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
      have copy := bytes ⟨i, idx⟩
      rw [loc] at copy
      rw [copy, preserved, original]
      have indexEq : 128 * ((pending input message.bytes.data).size / 128) + i = freshBlockBytes s + i := by
        rw [pendingEq, taken]; rfl
      have index : 128 * ((pending input message.bytes.data).size / 128) + i < (pending input message.bytes.data).size := by
        rw [indexEq, pendingEq]
        exact bound
      simp only [tail, Vector.toArray_ofFn, Array.getElem_ofFn]
      rw [← getElem!_pos (pending input message.bytes.data) _ index, indexEq, pendingEq,
        getElem!_pos message.bytes.data _ bound, getElem!_pos message.bytes _ bound]
      rfl

  refine ⟨path, abi, ⟨digest, newCount, residual⟩, digest.trans (seeded_chain_agrees _ _).symm, ?_⟩
  intro p away
  have noContext : ¬ (contextRegion s).Contains p := fun h => away (.inl h)
  have noFrame : ¬ (frameRegion s).Contains p := fun h => away (.inr h)
  exact (stable p (dstGap p (fun h => noContext (regionSlice_inside _ _ _ caller.contextValid df p h)))).trans
    ((caller.fresh_block_end_preserved g p (fun h => noFrame (regionSlice_inside _ _ _ caller.frameValid ff p h))
      (fun h => noContext (regionSlice_inside _ _ _ caller.contextValid hf p h))).trans
      (described_bytes caller.opening p (caller.save_away p noFrame) (caller.count_away p noContext)))

end Crypto.SHA512Update.X86_64
