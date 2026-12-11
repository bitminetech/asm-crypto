import Proofs.SHA512Update.RISCV64Caller
import Proofs.SHA512Update.RISCV64RefillControl

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText forwardEven segmentFromLoadedText)
open Crypto.Keccak256 (byteLength)

noncomputable def refillCount (s : CPU) := (refillAmount (described s)).toNat

theorem fill_size (s : CPU) : (fill s).toNat = (oldCount s).toNat % 128 := by
  rw [fill, BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem CallerMemory.refill_counts {base s message extent}
    (c : CallerMemory base s message extent) :
    refillCount s = min (messageCount s).toNat (128 - (fill s).toNat) := by
  have front := (described_replays (scope := updateScope base s extent) c.opening).2
  have cut : (128#64 - fill s).toNat = 128 - (fill s).toNat := by
    have small : (fill s).toNat ≤ (128#64).toNat := by
      rw [fill_size]
      exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
    exact BitVec.toNat_sub_of_le small
  unfold refillCount refillAmount room
  rw [front.remaining, front.filled, cut]
  split
  · exact (Nat.min_eq_left (by omega : (messageCount s).toNat ≤ 128 - (fill s).toNat)).symm
  · exact cut.trans (Nat.min_eq_right (by omega : 128 - (fill s).toNat ≤ (messageCount s).toNat)).symm

set_option maxRecDepth 8192 in
theorem CallerMemory.refill_setup {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64) :
    RefillPlacement (described s) := by
  let t := described s
  let front := execute refillCompare t
  let stage := refillSelected t
  let text := c.described_text
  have entry := (described_replays (scope := updateScope base s extent) c.opening).2
  have pc : t.pc = base + 60#64 := entry.cursor.trans (congrArg (base + ·) (if_neg active))
  have evenBase : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  have cmpSplit : update.take 23 ++ refillCompareImage ++ update.drop 26 = update := by decide +kernel
  have cmp : SegmentAccess refillCompareImage refillCompare t front :=
    segmentFromLoadedText base (update.take 23) refillCompareImage (update.drop 26) refillCompare
      pc (pc.symm ▸ forwardEven base 60 evenBase (by decide))
      (by rw [cmpSplit]; exact text.loaded) (byteLength update + 2) text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have compared := text.segment cmp refill_checked.1.1 rfl
  have select (small : (t.reg 18#5).toNat < (room t).toNat) :
      SegmentAccess refillSelectImage refillSelect front (execute refillSelect front) := by
    have next : front.pc = base + 72#64 := by
      change (execute refillCompare t).pc = _
      rw [compared_effect, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, if_pos small, BitVec.add_assoc]
      rfl
    have split : update.take 26 ++ refillSelectImage ++ update.drop 27 = update := by decide +kernel
    exact segmentFromLoadedText base (update.take 26) refillSelectImage (update.drop 27) refillSelect
      next (next.symm ▸ forwardEven base 72 evenBase (by decide))
      (by rw [split]; exact compared.loaded) (byteLength update + 2) compared.ram compared.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have selected : CallerText update base (byteLength update + 2) stage := by
    unfold stage refillSelected
    by_cases small : (t.reg 18#5).toNat < (room t).toNat
    · rw [if_pos small]
      exact compared.segment (select small) refill_checked.2.1.1 rfl
    · rw [if_neg small]
      exact compared
  have ready : stage.pc = base + 74#64 := by
    change (refillSelected t).pc = _
    rw [refill_selected, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc]
    rfl
  have split : update.take 27 ++ refillArgsImage ++ update.drop 31 = update := by decide +kernel
  exact ⟨cmp, select, segmentFromLoadedText base (update.take 27) refillArgsImage (update.drop 31) refillArgs
    ready (ready.symm ▸ forwardEven base 74 evenBase (by decide))
    (by rw [split]; exact selected.loaded) (byteLength update + 2) selected.ram selected.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)⟩

end Crypto.SHA512Update.RISCV64
