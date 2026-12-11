import Proofs.SHA512Update.RISCV64DirectResult
import Proofs.SHA512Update.RISCV64CompleteTail

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.SHA512Blocks.RISCV64 (returned snapshot)
open Crypto.SHA512Blocks.RISCV64.Caller (tailEnd tailReturned)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.SHA512Update.ARM64 (readInput StateMatches read_chain_word)
open Crypto.Reference.SHA512Update (chain ethLibChain updateByteList seeded_chain_agrees
  segmentBytes seeded_chain_from_segments refillBlockCount refillSize)
open Crypto.Reference.SHA512Blocks (compressBlocks readBlocks sha512Blocks)
open Crypto.ChaCha20 (readBytes)

attribute [local irreducible] returned afterGate described directTarget directPrepared opened

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem CallerMemory.fresh_direct_result {base s message extent}
    (c : CallerMemory base s message extent) (fresh : fill s = 0#64) (active : freshCount s ≠ 0#64)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64) :
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    let stage := freshEnd s
    let out := tailReturned stage (freshResidual s)
    BorrowedPhase (updateScope base s extent).protected s out ∧ ReturnResult s (tailEnd stage (freshResidual s)) out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.cells p = s.mem.cells p) := by
  let ctx := s.reg 10#5
  let input := readInput s.mem ctx
  let stage := freshEnd s
  let q := freshCount s
  let g : FreshDirect base s message extent := c.fresh_direct fresh active
  have fillNat : input.count.toNat % 128 = 0 := by
    have h := congrArg BitVec.toNat fresh
    rw [fill, BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h
    exact h
  have empty : input.tail.toArray.size = 0 := (Vector.size_toArray _).trans fillNat
  have refill : refillSize input message.bytes.data = 0 := by simp [refillSize, empty]
  have noRefill : refillBlockCount input message.bytes.data = 0 := by simp [refillBlockCount, empty]
  have countEq : q.toNat = message.bytes.size / 128 := (freshCount_nat s).trans (congrArg (· / 128) c.payload_count)
  have index : refillSize input message.bytes.data +
      128 * ((message.bytes.size - refillSize input message.bytes.data) / 128) = freshBytes s := by
    rw [refill, Nat.zero_add, Nat.sub_zero]
    exact congrArg (128 * ·) countEq.symm
  have total := (fresh_partition s).trans c.payload_count
  have effect := (described_replays (scope := updateScope base s extent) c.opening).2
  have ctxFit : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
  have counted : stage.mem.read64 (ctx + 64#64) = oldCount s + messageCount s := by
    rw [← effect.total]
    apply read64_eq_of_cells
    intro j
    let p := ctx + 64#64 + BitVec.ofNat 64 j.val
    let area := regionSlice (contextRegion s) 64 8
    have inCount : area.Contains p := caller_region_contains_offset _ (regionSlice_valid _ _ _ c.context_valid ctxFit) j.val j.isLt
    have inCtx := regionSlice_inside _ _ _ c.context_valid ctxFit p inCount
    have offFrame : ¬ (stackRegion s).Contains p := fun h => c.contextStack p ⟨inCtx, h⟩
    exact g.stable p (fun h => offFrame (regionSlice_inside _ _ _ c.stack_valid (by change 752 ≤ 864; decide) p h))
      (fun h => offFrame (regionSlice_inside _ _ _ c.stack_valid (by change 864 ≤ 864; decide) p h))
      (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid (by decide : 0 + 64 ≤ 64) ctxFit p ⟨h, inCount⟩)
  have stable (p : Addr) (noCtx : ¬ (contextRegion s).Contains p) (noFrame : ¬ (stackRegion s).Contains p) :
      stage.mem.cells p = s.mem.cells p :=
    (g.stable p
      (fun h => noFrame (regionSlice_inside _ _ _ c.stack_valid (by change 752 ≤ 864; decide) p h))
      (fun h => noFrame (regionSlice_inside _ _ _ c.stack_valid (by change 864 ≤ 864; decide) p h))
      (fun h => noCtx (regionSlice_inside _ _ _ c.context_valid (by change 64 ≤ 200; decide) p h))).trans
    (described_cells c.opening p (c.save_gap p noFrame) (c.count_gap p noCtx))
  have chainEq : (readInput stage.mem ctx).chain = chain input message.bytes.data := by
    have spec := seeded_chain_from_segments input message.bytes.data
    have segmentSpec : chain input message.bytes.data =
        compressBlocks input.chain
          (readBlocks (segmentBytes message.bytes.data 0 (128 * (message.bytes.size / 128))).toArray
            (message.bytes.size / 128)) := by
      rw [seeded_chain_agrees, refill, noRefill] at spec
      exact spec
    have compression : (readInput stage.mem ctx).chain =
        (sha512Blocks (Crypto.Reference.SHA512Blocks.readState (snapshot (freshCore s) q).state)
          (snapshot (freshCore s) q).data.toArray q.toNat).2 := by
      apply Crypto.Reference.SHA512Digest.stateWords_injective
      apply Vector.ext
      intro i hi
      let w : Fin 8 := ⟨i, hi⟩
      change (readInput stage.mem ctx).chain.words.get w = _
      rw [read_chain_word]
      have reg : (freshCore s).reg 10#5 = ctx := by
        have info := (described_replays (scope := updateScope base s extent) c.opening).2
        have state := gate_from_fresh (scope := updateScope base s extent) c.opening fresh (c.fresh_gate_admission fresh)
        have atCall := state.2.1.trans (congrArg (base + ·) (if_neg active))
        exact (direct_entry atCall).context.trans state.2.2.2.1
      change stage.mem.read64 (ctx + wordOffset w.val) = _
      rw [← reg]
      exact (g.core.reference w).2
    have bytesEq : freshBytes s = 128 * (message.bytes.size / 128) :=
      congrArg (128 * ·) countEq
    calc
      _ = _ := compression
      _ = compressBlocks input.chain
          (readBlocks (segmentBytes message.bytes.data 0 (freshBytes s)).toArray q.toNat) := by
        rw [g.coreState, g.coreData]
        rfl
      _ = compressBlocks input.chain
          (readBlocks (segmentBytes message.bytes.data 0 (128 * (message.bytes.size / 128))).toArray
            (message.bytes.size / 128)) :=
        congrArg₂ (fun n k => compressBlocks input.chain
          (readBlocks (segmentBytes message.bytes.data 0 n).toArray k)) bytesEq countEq
      _ = chain input message.bytes.data := segmentSpec.symm
  exact c.complete_tail g.tail g.replay fit (.inr empty) index total chainEq counted stable

end Crypto.SHA512Update.RISCV64
