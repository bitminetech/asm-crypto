import Proofs.SHA512Update.RISCV64FilledResult
import Proofs.SHA512Update.PayloadBlocks

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512Blocks.RISCV64 (snapshot returned)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.SHA512Update.ARM64 (readInput read_chain_word)
open Crypto.Reference.SHA512Update (pending refillSize refillBlockCount segmentBytes blockAt_segment)
open Crypto.Reference.SHA512Blocks (compressBlocks readBlocks sha512Blocks readState)
open Crypto.ChaCha20 (readBytes)

private theorem filledStage_eq (s : CPU) :
    filledStage s = refillAligned (described s) (refillCount s) := rfl

private theorem refillCore_eq (s : CPU) :
    refillCore s = refillEntry (described s) (refillCount s) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency true in
attribute [local irreducible] returned afterRefill described opened filledStage refillAligned refillEntry segmentBytes in
theorem CallerMemory.filled_reference {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size) :
    let input := readInput s.mem (s.reg 10#5)
    refillSize input message.bytes.data = refillCount s ∧
    refillBlockCount input message.bytes.data = 1 ∧
    (readInput (filledStage s).mem (s.reg 10#5)).chain =
      compressBlocks input.chain (readBlocks (pending input message.bytes.data) 1) := by
  let ctx := s.reg 10#5
  let input := readInput s.mem ctx
  let bytes := message.bytes.data
  let k := (fill s).toNat
  let n := refillCount s
  let stage := afterRefill s
  let core := refillCore s
  let front := c.refill_result active
  let g := c.filled_result active enough
  let dst := regionSlice (contextRegion s) (72 + k) n
  let oldTail := regionSlice (contextRegion s) 72 k
  let counted := regionSlice (contextRegion s) 64 8
  let hash := regionSlice (contextRegion s) 0 64
  have width : input.tail.toArray.size = k := (Vector.size_toArray _).trans (fill_size s).symm
  have pos : k ≠ 0 := fun h => active (BitVec.eq_of_toNat_eq h)
  have whole : k + n = 128 := g.total
  have df : 72 + k + n ≤ (contextRegion s).bytes := by change _ ≤ 200; omega
  have tf : 72 + k ≤ (contextRegion s).bytes := by change _ ≤ 200; omega
  have cf : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
  have hf : 0 + 64 ≤ (contextRegion s).bytes := by change 64 ≤ 200; decide
  have readyPC : stage.pc = base + 114#64 :=
    front.pc.trans (congrArg (base + ·) (if_neg (by omega : ¬ k + n < 128)))
  have enter := BufferSite.refill.enter_effect readyPC
  have describedFx := (described_replays (scope := updateScope base s extent) c.opening).2
  have stageCtx : stage.reg 8#5 = ctx := front.effect.context.trans describedFx.context
  have coreCtx : core.reg 10#5 = ctx := enter.context.trans stageCtx
  have coreData : core.reg 11#5 = ctx + 72#64 := enter.data.trans (congrArg (· + 72#64) stageCtx)
  have slot : stage.reg 2#5 + 104#64 = (regionSlice (stackRegion s) 856 8).base := by
    rw [front.frame]
    change s.reg 2#5 - 112#64 + 104#64 = s.reg 2#5 - 864#64 + 856#64
    bv_omega
  have keepCore (p : Addr) (h : (contextRegion s).Contains p) : core.mem.cells p = stage.mem.cells p := by
    rw [show core.mem = _ from BufferSite.refill.entry_memory stage, slot]
    exact Crypto.SHA512Blocks.RISCV64.Caller.preservesOtherWord _ _ _ _
      (caller_outside_delta _ (regionSlice_valid _ _ _ c.stack_valid (by change 864 ≤ 864; decide)) p
        (fun hit => c.contextStack p ⟨h, regionSlice_inside _ _ _ c.stack_valid
          (by change 864 ≤ 864; decide) p hit⟩))
  have keepFront (p : Addr) (h : (contextRegion s).Contains p) (oc : ¬ counted.Contains p)
      (od : ¬ dst.Contains p) : stage.mem.cells p = s.mem.cells p :=
    (front.stable p od).trans (described_cells c.opening p (c.save_gap p (fun st => c.contextStack p ⟨h, st⟩))
      (caller_outside_delta counted (regionSlice_valid _ _ _ c.context_valid cf) p oc))
  have seed : (snapshot core 1#64).state = readBytes s.mem ctx 64 := by
    apply Vector.ext
    intro i hi
    apply UInt8.toBitVec_inj.mp
    change (readBytes core.mem (core.reg 10#5) 64)[i].toBitVec = _
    simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, coreCtx]
    let p := ctx + BitVec.ofNat 64 i
    have ih : hash.Contains p := by
      have hs := caller_region_contains_offset hash (regionSlice_valid _ _ _ c.context_valid hf) i hi
      rw [show hash.base = ctx from BitVec.add_zero _] at hs
      exact hs
    have inside := regionSlice_inside _ _ _ c.context_valid hf p ih
    exact read8_of_cell p ((keepCore p inside).trans (keepFront p inside
      (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid (by decide : 0 + 64 ≤ 64) cf p ⟨ih, h⟩)
      (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid (by omega : 0 + 64 ≤ 72 + k) df p ⟨ih, h⟩)))
  have payload : (snapshot core 1#64).data = segmentBytes (pending input bytes) 0 128 := by
    apply Vector.ext
    intro i hi
    have small : i < 128 := hi
    apply UInt8.toBitVec_inj.mp
    let p := ctx + 72#64 + BitVec.ofNat 64 i
    have inside : (contextRegion s).Contains p := by
      change (contextRegion s).Contains (ctx + 72#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.context_valid _ (by change 72 + i < 200; omega)
    have inPending : i < (pending input bytes).size := by
      rw [pending, Array.size_append, width]
      exact small.trans_le enough
    change (readBytes core.mem (core.reg 11#5) 128)[i].toBitVec =
      (segmentBytes (pending input bytes) 0 128)[i].toBitVec
    have eq : (segmentBytes (pending input bytes) 0 128)[i]'small = (pending input bytes)[i]'inPending := by
      simp only [segmentBytes, Vector.getElem_ofFn, Nat.zero_add]
      exact getElem!_pos _ _ _
    apply Eq.trans _ (congrArg UInt8.toBitVec eq.symm)
    simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, coreData]
    rw [show ctx + 72#64 + BitVec.ofNat 64 i = p from rfl, read8_of_cell p (keepCore p inside)]
    change _ = ((input.tail.toArray ++ bytes)[i]'inPending).toBitVec
    by_cases early : i < k
    · have old := caller_region_contains_offset oldTail (regionSlice_valid _ _ _ c.context_valid tf) i early
      rw [read8_of_cell p (keepFront p inside
        (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid (by decide : 64 + 8 ≤ 72) tf p ⟨h, old⟩)
        (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid (le_refl (72 + k)) df p ⟨old, h⟩)),
        Array.getElem_append_left (by rwa [width])]
      change _ = ((readBytes s.mem (ctx + 72#64) _).toArray[i]'(show i < input.tail.toArray.size from by rwa [width])).toBitVec
      simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec]
      rfl
    · let j : Fin n := ⟨i - k, by omega⟩
      have index : i = k + j.val := by change i = k + (i - k); omega
      have loc : p = ctx + 72#64 + fill s + BitVec.ofNat 64 j.val := by
        change ctx + 72#64 + BitVec.ofNat 64 i = _
        rw [index, BitVec.ofNat_add, BitVec.add_assoc,
          show BitVec.ofNat 64 k = fill s from BitVec.ofNat_toNat 64 _]
        simp only [← BitVec.add_assoc]
      rw [loc, front.copied j, Array.getElem_append_right (by rw [width]; omega),
        getElem!_pos message.bytes j.val (j.isLt.trans_le front.takeFit)]
      simp only [width]
      rfl
  have takeEq : refillSize input bytes = n := by
    unfold refillSize
    rw [width, if_neg pos]
    change min (128 - k) message.bytes.size = refillCount s
    rw [c.refill_counts, c.payload_count, Nat.min_comm]
  have blockOne : refillBlockCount input bytes = 1 := by
    unfold refillBlockCount
    rw [width]
    simp [pos, takeEq, whole]
  refine ⟨takeEq, blockOne, ?_⟩
  have actual : (readInput (filledStage s).mem ctx).chain =
      (sha512Blocks (readState (snapshot core 1#64).state) (snapshot core 1#64).data.toArray 1).2 := by
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i hi
    let w : Fin 8 := ⟨i, hi⟩
    change (readInput (filledStage s).mem ctx).chain.words.get w = _
    rw [read_chain_word]
    change (filledStage s).mem.read64 (s.reg 10#5 + wordOffset w.val) = _
    rw [← describedFx.context, filledStage_eq, show core = _ from refillCore_eq s]
    exact full_refill_compression g.plan w
  have blocks : readBlocks (segmentBytes (pending input bytes) 0 128).toArray 1 =
      readBlocks (pending input bytes) 1 := by
    change [Crypto.Reference.SHA512Digest.blockAt (segmentBytes (pending input bytes) 0 128).toArray 0] = [_]
    exact congrArg (fun b => [b]) (blockAt_segment _ 0 128 0 (by decide))
  rw [actual, seed, payload]
  exact congrArg (compressBlocks input.chain) blocks

end Crypto.SHA512Update.RISCV64
