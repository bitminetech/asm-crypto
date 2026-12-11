import Proofs.SHA512Update.RISCV64RefillResult

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.SHA512Update.ARM64 (readInput StateMatches read_chain_word short_reference_chain short_reference_tail)
open Crypto.Reference.SHA512Update (pending count tail chain ethLibChain updateByteList seeded_chain_agrees pending_remainder)
open Crypto.ChaCha20 (readBytes)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency true in
attribute [local irreducible] afterRefill described opened finish in
theorem CallerMemory.partial_refill_result {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (short : (fill s).toNat + message.bytes.size < 128)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64) :
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    let stage := afterRefill s
    let out := finish stage
    BorrowedPhase (updateScope base s extent).protected s out ∧ ReturnResult s stage out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.cells p = s.mem.cells p) := by
  let ctx := s.reg 10#5
  let input := readInput s.mem ctx
  let stage := afterRefill s
  let out := finish stage
  let k := (fill s).toNat
  let n := refillCount s
  let dst := regionSlice (contextRegion s) (72 + k) n
  let counted := regionSlice (contextRegion s) 64 8
  let beforeCount := regionSlice (contextRegion s) 0 64
  let oldTail := regionSlice (contextRegion s) 72 k
  have g := c.refill_result active
  have size : n = message.bytes.size := by
    change refillCount s = _
    rw [c.refill_counts, c.payload_count, Nat.min_eq_left (by omega)]
  have under : k + n < 128 := by omega
  have pc := g.pc.trans (congrArg (base + ·) (if_pos under))
  obtain ⟨_, mid⟩ := g.replay
  have returnPlacement := c.return_admission mid pc g.frame g.saved
  obtain ⟨exit, abi⟩ := return_exact (scope := updateScope base s extent) returnPlacement
  obtain ⟨_, rear⟩ := BorrowedPhase.fromPoly (exit (c.permissions.preserved mid.permissions))
  have df : 72 + k + n ≤ (contextRegion s).bytes := by change _ ≤ 200; omega
  have cf : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
  have hf : 0 + 64 ≤ (contextRegion s).bytes := by change 64 ≤ 200; decide
  have tf : 72 + k ≤ (contextRegion s).bytes := by change _ ≤ 200; omega
  have cv := regionSlice_valid _ _ _ c.context_valid cf
  have hv := regionSlice_valid _ _ _ c.context_valid hf
  have tv := regionSlice_valid _ _ _ c.context_valid tf
  have still (p : Addr) (offStack : ¬ (stackRegion s).Contains p)
      (offCount : ¬ counted.Contains p) (offDst : ¬ dst.Contains p) : out.mem.cells p = s.mem.cells p :=
    (congrArg (fun m : Arm64.Memory => m.cells p) abi.memory).trans
      ((g.stable p offDst).trans (described_cells c.opening p (c.save_gap p offStack)
        (caller_outside_delta counted cv p offCount)))
  have effect := (described_replays (scope := updateScope base s extent) c.opening).2
  have countEq : (readInput out.mem ctx).count = count input message.bytes.data := by
    change out.mem.read64 (ctx + 64#64) = _
    rw [abi.memory]
    have keep : stage.mem.read64 (ctx + 64#64) = (described s).mem.read64 (ctx + 64#64) := by
      apply read64_eq_of_cells
      intro i
      let p := ctx + 64#64 + BitVec.ofNat 64 i.val
      have inCount : counted.Contains p := caller_region_contains_offset counted cv i.val i.isLt
      exact g.stable p (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid
        (by omega : 64 + 8 ≤ 72 + k) df p ⟨inCount, h⟩)
    rw [keep, effect.total]
    exact congrArg (oldCount s + ·) c.encoded.count
  have fillEq : input.tail.toArray.size = k := (Vector.size_toArray _).trans (fill_size s).symm
  have joined : (pending input message.bytes.data).size = k + n := by
    rw [pending, Array.size_append, fillEq]
    exact congrArg (k + ·) size.symm
  have refShort : (pending input message.bytes.data).size < 128 := joined.trans_lt under
  have hash : (readInput out.mem ctx).chain = chain input message.bytes.data := by
    rw [short_reference_chain input message.bytes.data refShort]
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i hi
    let w : Fin 8 := ⟨i, hi⟩
    change (readInput out.mem ctx).chain.words.get w = input.chain.words.get w
    rw [read_chain_word, read_chain_word]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    let p := ctx + BitVec.ofNat 64 (8 * w.val + j.val)
    have inHash : beforeCount.Contains p := by
      have h := caller_region_contains_offset beforeCount hv (8 * w.val + j.val)
        (by change 8 * w.val + j.val < 64; have := w.isLt; have := j.isLt; omega)
      rw [show beforeCount.base = ctx from BitVec.add_zero _] at h
      exact h
    have inCtx := regionSlice_inside _ _ _ c.context_valid hf p inHash
    exact still p (fun h => c.contextStack p ⟨inCtx, h⟩)
      (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid (by decide : 0 + 64 ≤ 64) cf p ⟨inHash, h⟩)
      (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid (by omega : 0 + 64 ≤ 72 + k) df p ⟨inHash, h⟩)
  have rem : (readInput out.mem ctx).count.toNat % 128 = k + n := by
    rw [countEq, ← pending_remainder input message.bytes.data fit, joined, Nat.mod_eq_of_lt under]
  have residual : (readInput out.mem ctx).tail.toArray = (tail input message.bytes.data fit).toArray := by
    rw [short_reference_tail input message.bytes.data fit refShort]
    apply Array.ext
    · rw [Vector.size_toArray, rem, joined]
    · intro i lhs rhs
      have ilt : i < k + n := joined ▸ rhs
      apply UInt8.toBitVec_inj.mp
      change ((readBytes out.mem (ctx + 72#64) ((readInput out.mem ctx).count.toNat % 128)).toArray[i]'lhs).toBitVec = _
      change _ = ((input.tail.toArray ++ message.bytes.data)[i]'rhs).toBitVec
      simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec]
      by_cases early : i < k
      · let p := ctx + 72#64 + BitVec.ofNat 64 i
        have within : oldTail.Contains p := caller_region_contains_offset oldTail tv i early
        have inCtx := regionSlice_inside _ _ _ c.context_valid tf p within
        rw [read8_of_cell p (still p (fun h => c.contextStack p ⟨inCtx, h⟩)
          (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid (by decide : 64 + 8 ≤ 72) tf p ⟨h, within⟩)
          (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid (le_refl (72 + k)) df p ⟨within, h⟩))]
        rw [Array.getElem_append_left (by rwa [fillEq])]
        change _ = ((readBytes s.mem (ctx + 72#64) _).toArray[i]'(show i < input.tail.toArray.size from by rwa [fillEq])).toBitVec
        simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec]
        rfl
      · let j : Fin n := ⟨i - k, by omega⟩
        have index : i = k + j.val := by change i = k + (i - k); omega
        have loc : ctx + 72#64 + BitVec.ofNat 64 i = ctx + 72#64 + fill s + BitVec.ofNat 64 j.val := by
          rw [index, BitVec.ofNat_add, BitVec.add_assoc,
            show BitVec.ofNat 64 k = fill s from BitVec.ofNat_toNat 64 _]
          simp only [← BitVec.add_assoc]
        rw [abi.memory, loc, g.copied j, Array.getElem_append_right (by rw [fillEq]; omega)]
        have bound : j.val < message.bytes.size := j.isLt.trans_le g.takeFit
        rw [getElem!_pos message.bytes j.val bound]
        simp only [fillEq]
        rfl
  exact ⟨⟨_, mid.append rear⟩, abi, ⟨hash, countEq, residual⟩,
    hash.trans (seeded_chain_agrees _ _).symm, fun p away =>
      still p (fun h => away (.inr h))
        (fun h => away (.inl (regionSlice_inside _ _ _ c.context_valid cf p h)))
        (fun h => away (.inl (regionSlice_inside _ _ _ c.context_valid df p h)))⟩

end Crypto.SHA512Update.RISCV64
