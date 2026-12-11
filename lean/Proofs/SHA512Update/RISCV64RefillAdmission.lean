import Proofs.SHA512Update.RISCV64Caller
import Proofs.SHA512Update.RISCV64RefillControl
import Proofs.SHA512Update.RISCV64FreshShortResult

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.SHA512Block.RISCV64 (seedUpdateInput runSeedCopy seedCopyAfterGuard seedCopyGuard seedCopyGuard_out)
open Crypto.SHA512Blocks.RISCV64.Caller (TailCopyMemory copyGuard_fromText copyMove_fromText seedCopy_keepsText)
open Crypto.SHA512OneShot.RISCV64 (runTailCopy_result)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText forwardEven segmentFromLoadedText)
open Crypto.Keccak256 (byteLength)

def refillCount (s : CPU) := (refillAmount (described s)).toNat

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
attribute [local irreducible] described opened in
noncomputable def CallerMemory.refill_plan {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64) :
    RefillPlan base (described s) (refillCount s) := by
  let t := described s
  let n := refillCount s
  let start := refillCopyStart t
  let run := runSeedCopy start n
  let src := regionSlice (descriptorRegion s extent) message.offset n
  let dst := regionSlice (contextRegion s) (72 + (fill s).toNat) n
  let placement := c.refill_setup active
  obtain ⟨front, describedEffect⟩ := described_replays (scope := updateScope base s extent) c.opening
  have pc : t.pc = base + 60#64 := describedEffect.cursor.trans (congrArg (base + ·) (if_neg active))
  have evenBase : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  obtain ⟨_, frontPath⟩ := BorrowedPhase.fromPoly (front c.permissions)
  obtain ⟨_, copyStartPath⟩ := BorrowedPhase.fromSeed (refill_borrowed placement) (c.permissions.preserved frontPath.permissions)
  have startPath := frontPath.append copyStartPath
  have text : CallerText update base (byteLength update + 2) start := c.updateCode.native startPath
  have amount := c.refill_counts
  have fillBound : (fill s).toNat < 128 := fill_size s ▸ Nat.mod_lt _ (by decide)
  have fillPositive : 0 < (fill s).toNat := by
    exact Nat.pos_of_ne_zero (fun eq => active (BitVec.eq_of_toNat_eq eq))
  have nLe : n ≤ message.bytes.size := by
    change refillCount s ≤ _
    rw [amount, c.payload_count]
    exact Nat.min_le_left _ _
  have nRoom : n ≤ 128 - (fill s).toNat := by
    change refillCount s ≤ _
    rw [amount]
    exact Nat.min_le_right _ _
  have nSmall : n ≤ 127 := by omega
  have sf : message.offset + n ≤ (descriptorRegion s extent).bytes := by
    change message.offset + n ≤ extent
    have offset := c.layout.2.2.1
    have bytes := c.layout.2.2.2
    have fits := c.fits
    omega
  have df : 72 + (fill s).toNat + n ≤ (contextRegion s).bytes := by change _ ≤ 200; omega
  have sv := regionSlice_valid _ _ _ c.descriptor_valid sf
  have dv := regionSlice_valid _ _ _ c.context_valid df
  have sourceAt : t.reg 9#5 = src.base := describedEffect.source.trans c.payload_source
  have destinationAt : t.reg 8#5 + 72#64 + t.reg 19#5 = dst.base := by
    rw [describedEffect.context, describedEffect.filled, BitVec.add_assoc, ← show BitVec.ofNat 64 (fill s).toNat = fill s from BitVec.ofNat_toNat 64 _,
      ← BitVec.ofNat_add]
    rfl
  have args := refill_args_effect t
  have source : start.reg 9#5 = src.base := args.2.2.2.2.1.trans sourceAt
  have target : start.reg 7#5 = dst.base := args.2.1.trans destinationAt
  have countEq : refillAmount t = BitVec.ofNat 64 n := (show BitVec.ofNat 64 (refillAmount t).toNat = refillAmount t from BitVec.ofNat_toNat 64 _).symm
  have startPC : start.pc = base + 86#64 := by
    rw [show start.pc = _ from args.2.2.2.2.2.2.2.1, pc, BitVec.add_assoc]
    rfl
  have inSource (i : Nat) (hi : i < n) : (descriptorRegion s extent).Contains (src.base + BitVec.ofNat 64 i) :=
    regionSlice_inside _ _ _ c.descriptor_valid sf _ (caller_region_contains_offset _ sv i hi)
  have inTarget (i : Nat) (hi : i < n) : (contextRegion s).Contains (dst.base + BitVec.ofNat 64 i) :=
    regionSlice_inside _ _ _ c.context_valid df _ (caller_region_contains_offset _ dv i hi)
  have apart (i : Nat) (hi : i < n) : n ≤ (src.base + BitVec.ofNat 64 i - dst.base).toNat :=
    caller_outside_delta dst dv _ (fun h => c.contextDescriptor _
      ⟨regionSlice_inside _ _ _ c.context_valid df _ h, inSource i hi⟩)
  have copy : TailCopyMemory base start n true := by
    refine ⟨text, startPC, startPC.symm ▸ forwardEven base 86 evenBase (by decide), by omega,
      args.1.trans countEq, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [source, target]
      exact apart i hi
    · intro positive
      rw [source]
      exact c.descriptorRAM.offset sf positive
    · intro positive
      rw [target]
      exact c.contextRAM.offset df positive
    · intro i hi
      rw [source]
      exact startPath.keepsRead _ _ (c.descriptorRead _ (inSource i hi))
    · intro i hi
      rw [target]
      change start.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
      have perm (p : Addr) : start.mem.perm p = s.mem.perm p := startPath.permissions p
      rw [allPerm_eq_of_perm perm]
      exact c.contextWrite _ (inTarget i hi)
  have guard (i : Nat) (hi : i ≤ n) := copyGuard_fromText copy i hi (seedCopy_keepsText copy i hi)
  have move (i : Nat) (hi : i < n) := copyMove_fromText copy ⟨i, hi⟩
    ((seedCopy_keepsText copy i (Nat.le_of_lt hi)).segment (guard i (Nat.le_of_lt hi)) (by decide +kernel) rfl)
  have atGate := (seedCopy_keepsText copy n (Nat.le_refl _)).segment (guard n (Nat.le_refl _)) (by decide +kernel) rfl
  have result := runTailCopy_result start n copy.fit copy.count copy.separate n (Nat.le_refl _)
  have zero : run.reg 6#5 = 0#64 := result.count.trans (by rw [Nat.sub_self])
  have gatePC : (refillCopyDone t n).pc = base + 106#64 := by
    change (seedCopyGuard.step run).pc = _
    rw [seedCopyGuard_out run zero, Crypto.RISCV64.pc_advance, result.pc, startPC, BitVec.add_assoc]
    rfl
  have split : update.take 38 ++ refillGateImage ++ update.drop 40 = update := by decide +kernel
  exact ⟨pc, placement, countEq, nSmall, fun i hi => by rw [sourceAt, destinationAt]; exact apart i hi,
    ⟨fun i => guard i.val (by omega), fun i => move i.val i.isLt⟩,
    segmentFromLoadedText base (update.take 38) refillGateImage (update.drop 40) refillGate gatePC
      (gatePC.symm ▸ forwardEven base 106 evenBase (by decide))
      (by rw [split]; exact atGate.loaded) (byteLength update + 2) atGate.ram atGate.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)⟩

end Crypto.SHA512Update.RISCV64
