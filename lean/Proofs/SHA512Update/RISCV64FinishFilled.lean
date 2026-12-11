import Proofs.SHA512Update.RISCV64FilledReference
import Proofs.SHA512Update.RISCV64CompleteTail

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.SHA512Blocks.RISCV64.Caller (tailEnd tailReturned)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.SHA512Update.ARM64 (readInput StateMatches)
open Crypto.Reference.SHA512Update (chain ethLibChain updateByteList refillSize seeded_chain_agrees
  seeded_chain_from_segments segmentBytes pending)
open Crypto.Reference.SHA512Blocks (compressBlocks readBlocks)

def filledCount (s : CPU) := ((filledStage s).reg 18#5) >>> 7
def filledBytes (s : CPU) := 128 * (filledCount s).toNat
def filledResidual (s : CPU) := ((filledStage s).reg 18#5).toNat % 128

theorem filledCount_nat (s : CPU) : (filledCount s).toNat = ((filledStage s).reg 18#5).toNat / 128 := by
  rw [filledCount, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem filledBytes_val (s : CPU) : filledCount s <<< 7 = BitVec.ofNat 64 (filledBytes s) := by
  apply BitVec.eq_of_toNat_eq
  rw [show filledBytes s = 128 * (((filledStage s).reg 18#5).toNat / 128) by rw [filledBytes, filledCount_nat],
    filledCount, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  change ((((filledStage s).reg 18#5).toNat / 128) * 128) % 2^64 =
    (128 * ((((filledStage s).reg 18#5).toNat) / 128)) % 2^64
  rw [Nat.mul_comm]

theorem CallerMemory.filled_partition {base s message extent} (c : CallerMemory base s message extent)
    (active : fill s ≠ 0#64) (enough : 128 ≤ (fill s).toNat + message.bytes.size) :
    refillCount s + filledBytes s + filledResidual s = message.bytes.size := by
  have remain := (c.filled_result active enough).remaining
  have size := (c.refill_result active).takeFit
  rw [filledBytes, filledCount_nat, filledResidual, remain]
  omega

/-- The private RAM and digest spans that may change before the final tail copy. -/
def FilledPreserves (s stage : CPU) : Prop :=
  ∀ p, ¬ (regionSlice (stackRegion s) 0 752).Contains p →
    ¬ (regionSlice (stackRegion s) 856 8).Contains p →
    ¬ (regionSlice (contextRegion s) 0 64).Contains p →
    ¬ (regionSlice (contextRegion s) 72 128).Contains p →
    stage.mem.cells p = (described s).mem.cells p

theorem CallerMemory.filled_preserves {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size) :
    FilledPreserves s (filledStage s) := by
  let g := c.filled_result active enough
  intro p a b h noBuffer
  apply g.stable p a b h
  intro inside
  have inner : (regionSlice (regionSlice (contextRegion s) 72 128) (fill s).toNat (refillCount s)).Contains p := by
    change (regionSlice (contextRegion s) (72 + (fill s).toNat) (refillCount s)).Contains p at inside
    have same : regionSlice (regionSlice (contextRegion s) 72 128) (fill s).toNat (refillCount s) =
        regionSlice (contextRegion s) (72 + (fill s).toNat) (refillCount s) := by
      unfold regionSlice
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same.symm ▸ inside
  have outer := regionSlice_valid (contextRegion s) 72 128 c.context_valid (by change 200 ≤ 200; decide)
  exact noBuffer (regionSlice_inside _ _ _ outer (by
    change (fill s).toNat + refillCount s ≤ 128
    exact g.total.le) p inner)


set_option maxRecDepth 8192 in
attribute [local irreducible] described opened filledStage in
theorem CallerMemory.filled_saved {base s stage message extent} (c : CallerMemory base s message extent)
    (sp : stage.reg 2#5 = s.reg 2#5 - 112#64) (stable : FilledPreserves s stage) :
    ∀ i : Fin 13, stage.mem.read64 (stage.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register := by
  intro i
  rw [sp, ← c.saved_word i]
  apply read64_eq_of_cells
  intro j
  let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  let saved := regionSlice (stackRegion s) 752 104
  have sf : 752 + 104 ≤ (stackRegion s).bytes := by change 856 ≤ 864; decide
  have atSaved : saved.base = savedBase s := by
    change s.reg 2#5 - 864#64 + 752#64 = s.reg 2#5 - 112#64
    bv_omega
  have inside : saved.Contains p := by
    unfold p
    rw [← atSaved, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ c.stack_valid sf) _
      (by change 8 * i.val + j.val < 104; have := i.isLt; have := j.isLt; omega)
  have inStack := regionSlice_inside _ _ _ c.stack_valid sf p inside
  have noCtx : ¬ (contextRegion s).Contains p := fun h => c.contextStack p ⟨h, inStack⟩
  exact stable p
    (fun h => regionSlices_disjoint _ _ _ _ _ c.stack_valid (by decide : 0 + 752 ≤ 752) sf p ⟨h, inside⟩)
    (fun h => regionSlices_disjoint _ _ _ _ _ c.stack_valid (by decide : 752 + 104 ≤ 856)
      (by change 864 ≤ 864; decide) p ⟨inside, h⟩)
    (fun h => noCtx (regionSlice_inside _ _ _ c.context_valid (by change 64 ≤ 200; decide) p h))
    (fun h => noCtx (regionSlice_inside _ _ _ c.context_valid (by change 200 ≤ 200; decide) p h))

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency true in
attribute [local irreducible] described opened filledStage in
theorem CallerMemory.finish_filled {base s stage message extent} (c : CallerMemory base s message extent)
    (site : TailSite base s stage message (refillCount s + filledBytes s) (filledResidual s))
    (replay : BorrowedPhase (updateScope base s extent).protected s stage)
    (stable : FilledPreserves s stage)
    (active : fill s ≠ 0#64) (enough : 128 ≤ (fill s).toNat + message.bytes.size)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64)
    (digest : let input := readInput s.mem (s.reg 10#5)
      (readInput stage.mem (s.reg 10#5)).chain =
        compressBlocks (compressBlocks input.chain (readBlocks (pending input message.bytes.data) 1))
          (readBlocks (segmentBytes message.bytes.data (refillCount s) (filledBytes s)).toArray
            (filledCount s).toNat)) :
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    let out := tailReturned stage (filledResidual s)
    BorrowedPhase (updateScope base s extent).protected s out ∧
      ReturnResult s (tailEnd stage (filledResidual s)) out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.cells p = s.mem.cells p) := by
  let ctx := s.reg 10#5
  let input := readInput s.mem ctx
  have ref := c.filled_reference active enough
  have room := (c.refill_result active).endFit
  have gn := (c.filled_result active enough).remaining
  have cut : (filledCount s).toNat = (message.bytes.size - refillCount s) / 128 :=
    (filledCount_nat s).trans (congrArg (· / 128) gn)
  have index : refillSize input message.bytes.data +
      128 * ((message.bytes.size - refillSize input message.bytes.data) / 128) =
      refillCount s + filledBytes s := by rw [ref.1, ← cut]; rfl
  have chainEq : (readInput stage.mem ctx).chain = chain input message.bytes.data := by
    have spec := seeded_chain_from_segments input message.bytes.data
    rw [seeded_chain_agrees, ref.1, ref.2.1, show message.bytes.data.size = message.bytes.size from rfl] at spec
    dsimp only at spec
    rw [← cut] at spec
    exact digest.trans spec.symm
  have before := (described_replays (scope := updateScope base s extent) c.opening).2
  have counted : stage.mem.read64 (ctx + 64#64) = oldCount s + messageCount s := by
    rw [← before.total]
    apply read64_eq_of_cells
    intro j
    let p := ctx + 64#64 + BitVec.ofNat 64 j.val
    let area := regionSlice (contextRegion s) 64 8
    have cf : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
    have inCount : area.Contains p := caller_region_contains_offset _ (regionSlice_valid _ _ _ c.context_valid cf) j.val j.isLt
    have inCtx := regionSlice_inside _ _ _ c.context_valid cf p inCount
    have offFrame : ¬ (stackRegion s).Contains p := fun h => c.contextStack p ⟨inCtx, h⟩
    exact stable p (fun h => offFrame (regionSlice_inside _ _ _ c.stack_valid (by change 752 ≤ 864; decide) p h))
      (fun h => offFrame (regionSlice_inside _ _ _ c.stack_valid (by change 864 ≤ 864; decide) p h))
      (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid (by decide : 0 + 64 ≤ 64) cf p ⟨h, inCount⟩)
      (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid (by decide : 64 + 8 ≤ 72)
        (by change 200 ≤ 200; decide) p ⟨inCount, h⟩)
  have keep (p : Addr) (noCtx : ¬ (contextRegion s).Contains p) (noFrame : ¬ (stackRegion s).Contains p) :
      stage.mem.cells p = s.mem.cells p :=
    (stable p (fun h => noFrame (regionSlice_inside _ _ _ c.stack_valid (by change 752 ≤ 864; decide) p h))
      (fun h => noFrame (regionSlice_inside _ _ _ c.stack_valid (by change 864 ≤ 864; decide) p h))
      (fun h => noCtx (regionSlice_inside _ _ _ c.context_valid (by change 64 ≤ 200; decide) p h))
      (fun h => noCtx (regionSlice_inside _ _ _ c.context_valid (by change 200 ≤ 200; decide) p h))).trans
        (described_cells c.opening p (c.save_gap p noFrame) (c.count_gap p noCtx))
  exact c.complete_tail site replay fit (.inl ref.2.1) index (c.filled_partition active enough) chainEq counted keep

end Crypto.SHA512Update.RISCV64
