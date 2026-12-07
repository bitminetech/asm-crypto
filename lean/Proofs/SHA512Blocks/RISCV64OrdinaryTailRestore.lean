import Proofs.SHA512Blocks.RISCV64OrdinaryTailSetup
import Proofs.Poly1305.RISCV64MacFinish

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.ARM64.Imported (caller_read_of_bytes)

private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.update
private abbrev imageBytes := Crypto.Keccak256.byteLength image + 2
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText)

structure SHAUpdateReturnMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base imageBytes s
  pc : s.pc = base + 192#64
  even : s.pc.toNat % 2 = 0
  stackAligned : (s.reg 2#5).toNat % 8 = 0
  stackRAM : RAMWindow (s.reg 2#5) 104
  readable : ∀ j < 104, s.mem.canRead (s.reg 2#5 + BitVec.ofNat 64 j) 1 = true

set_option maxRecDepth 8192 in
theorem seedUpdateReturn_fromMemory {base : Addr} {s : CPU} (entry : SHAUpdateReturnMemory base s) :
    SegmentAccess seedUpdateReturnImage (callerLeave 0) s (execute (callerLeave 0) s) := by
  have split : image.take 67 ++ seedUpdateReturnImage ++ image.drop 82 = image := by decide +kernel
  have grants (a : Access) (h : a ∈ dataEvents (callerLeave 0) s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [caller_return_events] at h
    obtain ⟨slot, member, rfl⟩ := List.mem_map.mp h
    have checked : List.all frameSlots (fun slot : FrameSlot => decide (slot.index < 13)) = true := by decide +kernel
    have fit := of_decide_eq_true (List.all_eq_true.mp checked slot member)
    have pos : frameSlotAddress 0 s slot = s.reg 2#5 + BitVec.ofNat 64 (8 * slot.index) := by
      simp [frameSlotAddress, savedOffset]
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq, pos]
    have aligned : (BitVec.ofNat 64 (8 * slot.index)).toNat % 8 = 0 := by
      rw [BitVec.toNat_ofNat]
      omega
    refine ⟨⟨aligned_add _ _ entry.stackAligned aligned, ?_⟩,
      entry.stackRAM.offset (k := 8 * slot.index) (size := 8) (by omega) (by decide)⟩
    apply caller_read_of_bytes
    intro j h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.readable _ (by omega)
  exact segmentFromLoadedText base (image.take 67) seedUpdateReturnImage (image.drop 82) (callerLeave 0)
    entry.pc entry.even (by rw [split]; exact entry.text.loaded) imageBytes entry.text.ram entry.text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun a h => (grants a h).1) (fun a h => (grants a h).2)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase forwardEven)
open Crypto.SHA512OneShot.RISCV64 (runTailCopy_result tailCopySetup_effect)
open Crypto.Keccak256 (logical_read_one)

set_option maxRecDepth 8192 in
private theorem ordinaryCopyPrefix {base : Addr} {s : CPU} {n : Nat} {scope : Crypto.Baseline.BorrowScope}
    (memory : TailCopyMemory base s n) (k : Nat) (fits : k ≤ n) :
    ScopedSeedPhase scope s (runSeedCopy s k) := by
  induction k with
  | zero => exact .refl scope _
  | succ k ih =>
    have text := seedCopy_keepsText memory k (by omega)
    have test := copyGuard_fromText memory k (by omega) text
    have body := copyMove_fromText memory ⟨k, by omega⟩ (text.segment test (by decide +kernel) rfl)
    have first : ScopedSeedPhase scope _ _ :=
      ScopedSeedPhase.segment test copyGuard_checked.1 copyGuard_checked.2 copyGuard_decode
    have second : ScopedSeedPhase scope _ _ :=
      ScopedSeedPhase.segment body (by decide +kernel) (by decide +kernel) copyMove_decode
    rw [move_then_jump] at second
    exact (ih (by omega)).trans (first.trans second)

set_option maxRecDepth 8192 in
theorem ordinaryCopyDone {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (tailEnd (afterBlocks (updateEntry c.view)) (tailLength c)) := by
  let before := afterBlocks (updateEntry c.view)
  let start := tailStart before
  let n := tailLength c
  have setup := ordinaryTailSetup c
  obtain ⟨a, b⟩ := ordinaryAfterBlocks_borrowed c
  have prep : ScopedSeedPhase c.memory.scope before start :=
    ScopedSeedPhase.segment setup.args copySetup_checked.1 copySetup_checked.2 copySetup_decode
  have copyPath : ScopedSeedPhase c.memory.scope start (runSeedCopy start n) :=
    ordinaryCopyPrefix setup.memory n (Nat.le_refl _)
  have text := seedCopy_keepsText setup.memory n (Nat.le_refl _)
  have stop : ScopedSeedPhase c.memory.scope (runSeedCopy start n) (tailEnd before n) :=
    ScopedSeedPhase.segment (copyGuard_fromText setup.memory n (Nat.le_refl _) text)
      copyGuard_checked.1 copyGuard_checked.2 copyGuard_decode
  obtain ⟨e, path⟩ := BorrowedPhase.fromSeed (prep.trans (copyPath.trans stop)) (c.scoped.preserved b.permissions)
  exact ⟨a ++ e, b.append path⟩

theorem copyReturnGeometry {base : Addr} (c : Invocation base) :
    let before := afterBlocks (updateEntry c.view)
    let after := tailEnd before (tailLength c)
    after.pc = base + 176#64 + 190#64 ∧ after.reg 2#5 = c.memory.frame.base + 752#64 := by
  let before := afterBlocks (updateEntry c.view)
  let start := tailStart before
  let n := tailLength c
  let copied := runSeedCopy start n
  have setup := ordinaryTailSetup c
  have view := runTailCopy_result start n setup.memory.fit setup.memory.count setup.memory.separate n (Nat.le_refl _)
  have done : copied.reg 6#5 = 0#64 := view.count.trans (by rw [Nat.sub_self])
  have step : seedCopyAfterGuard copied = _ := seedCopyGuard_out copied done
  change (seedCopyAfterGuard copied).pc = base + 176#64 + 190#64 ∧
    (seedCopyAfterGuard copied).reg 2#5 = c.memory.frame.base + 752#64
  rw [step]
  refine ⟨?_, ?_⟩
  · change copied.pc + 20#64 = _
    rw [show copied.pc = _ from view.pc, show start.pc = _ from setup.memory.pc, BitVec.add_assoc]
    rfl
  · change copied.reg 2#5 = _
    rw [view.regs 2#5 (by decide) (by decide) (by decide) (by decide),
      show start.reg 2#5 = _ from (tailCopySetup_effect before).stack, show before.reg 2#5 = _ from (ordinaryTailEntry c).stack]
    change c.view.reg 2#5 - 432#64 = c.view.reg 2#5 - 1184#64 + 752#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl

abbrev copyReturned {base : Addr} (c : Invocation base) :=
  tailReturned (afterBlocks (updateEntry c.view)) (tailLength c)

abbrev copyDone {base : Addr} (c : Invocation base) :=
  tailEnd (afterBlocks (updateEntry c.view)) (tailLength c)

abbrev copyStatus {base : Addr} (c : Invocation base) :=
  tailStatus (afterBlocks (updateEntry c.view)) (tailLength c)

structure UpdateClose {base : Addr} (c : Invocation base) where
  status : SegmentAccess seedUpdateStatusImage seedFinalizeStatus (copyDone c) (copyStatus c)
  restored : SegmentAccess seedUpdateReturnImage (callerLeave 0) (copyStatus c) (copyReturned c)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def ordinaryUpdateClose {base : Addr} (c : Invocation base) {events}
    (path : Crypto.Ed25519.PublicKey.RISCV64.BorrowedSailTrace
      c.memory.scope.protected c.view events (copyDone c)) : UpdateClose c := by
  let copied := copyDone c
  let status := copyStatus c
  have endGeometry := copyReturnGeometry c
  have code := (c.codeSlice image 176 imageBytes (by decide +kernel) (by decide +kernel)
    (by unfold imageBytes; omega) c.caller.code.updateCode).native path
  have baseEven : base.toNat % 2 = 0 := by have := c.caller.imageAligned; omega
  have updateEven := forwardEven base 176 baseEven (by decide)
  have copiedEven : copied.pc.toNat % 2 = 0 :=
    (congrArg (fun p : Addr => p.toNat % 2 = 0) endGeometry.1).mpr (forwardEven _ 190 updateEven (by decide))
  have statusSlice : image.take 66 ++ seedUpdateStatusImage ++ image.drop 67 = image := by decide +kernel
  have statusPlaced : SegmentAccess seedUpdateStatusImage seedFinalizeStatus copied status :=
    segmentFromLoadedText (base + 176#64) (image.take 66) seedUpdateStatusImage (image.drop 67)
      seedFinalizeStatus endGeometry.1 copiedEven (by rw [statusSlice]; exact code.loaded) imageBytes code.ram code.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have statusCode := code.segment statusPlaced status_checked.1 rfl
  let through := Crypto.Ed25519.PublicKey.RISCV64.borrowedSegment_observed statusPlaced
    status_checked.1 status_checked.2 seedUpdateStatus_decode (c.scoped.preserved path.permissions)
  have both := path.append through
  have statusEffect := seedFinalizeStatus_effect copied
  have statusAt : status.pc = base + 176#64 + 192#64 := by
    rw [show status.pc = _ from statusEffect.2.2.2, show copied.pc = _ from endGeometry.1, BitVec.add_assoc]
    rfl
  have stack : status.reg 2#5 = c.memory.frame.base + 752#64 := statusEffect.2.1.trans endGeometry.2
  have frame := c.spanRAM c.memory.frame c.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  have frameAligned : c.memory.frame.base.toNat % 8 = 0 := by
    have aligned := c.caller.stackAligned
    change (c.view.reg 2#5 - 1184#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    change (2^64 - 1184 + (c.cpu.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have memory : SHAUpdateReturnMemory (base + 176#64) status := by
    refine ⟨statusCode, statusAt, ?_, ?_, ?_, ?_⟩
    · rw [statusAt]
      exact forwardEven _ 192 updateEven (by decide)
    · rw [stack]
      exact aligned_add _ _ frameAligned (by decide)
    · rw [stack]
      exact frame.offset (k := 752) (size := 104) (by change 752 + 104 ≤ 1184; decide) (by decide)
    · intro j fit
      rw [stack, BitVec.add_assoc, ← show BitVec.ofNat 64 752 = 752#64 from rfl, ← BitVec.ofNat_add]
      exact both.keepsRead _ 1 (logical_read_one c.caller.memory (.inr (.inr (.inl
        (caller_region_contains_offset _ c.caller.memory.frameValid _ (by change 752 + j < 1184; omega))))))
  exact ⟨statusPlaced, seedUpdateReturn_fromMemory memory⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem ordinaryUpdate_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (copyReturned c) := by
  obtain ⟨front, path⟩ := ordinaryCopyDone c
  let close := ordinaryUpdateClose c path
  have status := Crypto.Ed25519.PublicKey.RISCV64.borrowedSegment_observed close.status
    status_checked.1 status_checked.2 seedUpdateStatus_decode (c.scoped.preserved path.permissions)
  have both := path.append status
  have restored := Crypto.Ed25519.PublicKey.RISCV64.borrowedSegment_observed close.restored
    tail_checked.1 tail_checked.2 seedUpdateTail_decode (c.scoped.preserved both.permissions)
  exact ⟨_, both.append restored⟩

end Crypto.SHA512Blocks.RISCV64.Caller
