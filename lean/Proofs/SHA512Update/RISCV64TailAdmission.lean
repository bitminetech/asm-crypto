import Proofs.SHA512Update.RISCV64Caller
import Proofs.SHA512Blocks.RISCV64OrdinaryTailRestore

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512Blocks.RISCV64.Caller (tailStart tailEnd tailStatus UpdateTailPlacement TailCopyMemory
  SHAUpdateReturnMemory copyGuard_fromText copyMove_fromText seedCopy_keepsText seedUpdateReturn_fromMemory)
open Crypto.SHA512OneShot.RISCV64 (runTailCopy_result tailCopySetup_effect)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace forwardEven segmentFromLoadedText)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlot allPerm_eq_of_perm)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)
open Crypto.Keccak256 (byteLength)

structure TailSite (base : Addr) (entry phase : CPU) (message : Crypto.Reference.ByteList) (offset count : Nat) : Prop where
  pc : phase.pc = base + 162#64
  context : phase.reg 8#5 = entry.reg 10#5
  stack : phase.reg 2#5 = entry.reg 2#5 - 112#64
  payload : phase.reg 9#5 = entry.reg 11#5 + BitVec.ofNat 64 (message.offset + offset)
  length : phase.reg 18#5 &&& 127#64 = BitVec.ofNat 64 count
  fits : offset + count ≤ message.bytes.size
  small : count < 128
  saved : ∀ i : Fin 13, phase.mem.read64 (phase.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
    entry.reg (frameSlot i.val).register

structure TailAdmission (entry phase : CPU) (count : Nat) : Prop where
  plan : UpdateTailPlacement phase count
  length : (tailStart phase).reg 6#5 = BitVec.ofNat 64 count
  apart : ∀ i < count, count ≤ ((tailStart phase).reg 9#5 + BitVec.ofNat 64 i - (tailStart phase).reg 7#5).toNat
  stack : (tailEnd phase count).reg 2#5 = entry.reg 2#5 - 112#64
  cursor : (tailEnd phase count).pc = phase.pc + 28#64
  saved : ∀ i : Fin 13, (tailEnd phase count).mem.read64 ((tailEnd phase count).reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
    entry.reg (frameSlot i.val).register

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem CallerMemory.tail_admission {base s phase message extent offset count events}
    (c : CallerMemory base s message extent) (g : TailSite base s phase message offset count)
    (path : BorrowedSailTrace (updateScope base s extent).protected s events phase) :
    TailAdmission s phase count := by
  let start := tailStart phase
  let run := runSeedCopy start count
  let ending := tailEnd phase count
  let status := tailStatus phase count
  let src := regionSlice (descriptorRegion s extent) (message.offset + offset) count
  let dst := regionSlice (contextRegion s) 72 count
  have evenBase : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  have even : phase.pc.toNat % 2 = 0 := g.pc.symm ▸ forwardEven base 162 evenBase (by decide)
  have text := c.updateCode.native path
  have split : update.take 57 ++ seedUpdateCopySetupImage ++ update.drop 59 = update := by decide +kernel
  have args : SegmentAccess seedUpdateCopySetupImage seedUpdateCopySetup phase start :=
    segmentFromLoadedText base (update.take 57) seedUpdateCopySetupImage (update.drop 59)
      seedUpdateCopySetup g.pc even (by rw [split]; exact text.loaded) (byteLength update + 2) text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have after := text.segment args copySetup_checked.1 rfl
  have control := tailCopySetup_effect phase
  have startMem : start.mem = phase.mem := control.memory
  have startSP : start.reg 2#5 = phase.reg 2#5 := control.stack
  have srcFit : message.offset + offset + count ≤ (descriptorRegion s extent).bytes := by
    change message.offset + offset + count ≤ extent
    have hx := c.layout.2.2.1
    have hy := c.layout.2.2.2
    have hz := c.fits
    have hw := g.fits
    omega
  have dstFit : 72 + count ≤ (contextRegion s).bytes := by change 72 + count ≤ 200; have := g.small; omega
  have sv := regionSlice_valid _ _ _ c.descriptor_valid srcFit
  have dv := regionSlice_valid _ _ _ c.context_valid dstFit
  have sourceAt : start.reg 9#5 = src.base := control.source.trans g.payload
  have targetAt : start.reg 7#5 = dst.base := control.destination.trans (congrArg (· + 72#64) g.context)
  have startPC : start.pc = base + 170#64 := by rw [show start.pc = _ from control.cursor, g.pc, BitVec.add_assoc]; rfl
  have byteCount : start.reg 6#5 = BitVec.ofNat 64 count := control.bytes.trans g.length
  have sourceContains (j : Nat) (inside : j < count) : (descriptorRegion s extent).Contains (src.base + BitVec.ofNat 64 j) :=
    regionSlice_inside _ _ _ c.descriptor_valid srcFit _ (caller_region_contains_offset _ sv j inside)
  have targetContains (j : Nat) (inside : j < count) : (contextRegion s).Contains (dst.base + BitVec.ofNat 64 j) :=
    regionSlice_inside _ _ _ c.context_valid dstFit _ (caller_region_contains_offset _ dv j inside)
  have copy : TailCopyMemory base start count := by
    refine ⟨after, startPC, startPC.symm ▸ forwardEven base 170 evenBase (by decide), by have := g.small; omega,
      byteCount, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [sourceAt, targetAt]
      exact caller_outside_delta dst dv _ (fun h => c.contextDescriptor _
        ⟨regionSlice_inside _ _ _ c.context_valid dstFit _ h, sourceContains j hj⟩)
    · intro positive
      rw [sourceAt]
      exact c.descriptorRAM.offset srcFit positive
    · intro positive
      rw [targetAt]
      exact c.contextRAM.offset dstFit positive
    · intro j hj
      rw [sourceAt, startMem]
      exact path.keepsRead _ _ (c.descriptorRead _ (sourceContains j hj))
    · intro j hj
      rw [targetAt, startMem]
      change phase.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
      rw [allPerm_eq_of_perm path.permissions]
      exact c.contextWrite _ (targetContains j hj)
  have guard (i : Nat) (hi : i ≤ count) := copyGuard_fromText copy i hi (seedCopy_keepsText copy i hi)
  have move (i : Nat) (hi : i < count) := copyMove_fromText copy ⟨i, hi⟩
    ((seedCopy_keepsText copy i (Nat.le_of_lt hi)).segment (guard i (Nat.le_of_lt hi)) (by decide +kernel) rfl)
  have endText : CallerText update base (byteLength update + 2) ending :=
    (seedCopy_keepsText copy count (Nat.le_refl _)).segment (guard count (Nat.le_refl _)) (by decide +kernel) rfl
  have result := runTailCopy_result start count copy.fit copy.count copy.separate count (Nat.le_refl _)
  have zero : run.reg 6#5 = 0#64 := result.count.trans (by rw [Nat.sub_self])
  have endState : ending = run.advance 20 := seedCopyGuard_out run zero
  have endPC : ending.pc = base + 190#64 := by
    rw [endState, Crypto.RISCV64.pc_advance, result.pc, startPC, BitVec.add_assoc]
    rfl
  have endSP : ending.reg 2#5 = s.reg 2#5 - 112#64 := by
    rw [endState, Crypto.RISCV64.reg_advance, result.regs 2#5 (by decide) (by decide) (by decide) (by decide),
      startSP, g.stack]
  have statSplit : update.take 66 ++ seedUpdateStatusImage ++ update.drop 67 = update := by decide +kernel
  have placed : SegmentAccess seedUpdateStatusImage seedFinalizeStatus ending status :=
    segmentFromLoadedText base (update.take 66) seedUpdateStatusImage (update.drop 67)
      seedFinalizeStatus endPC (endPC.symm ▸ forwardEven base 190 evenBase (by decide))
      (by rw [statSplit]; exact endText.loaded) (byteLength update + 2) endText.ram endText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have stat := seedFinalizeStatus_effect ending
  have statPC : status.pc = base + 192#64 := by
    rw [show status.pc = _ from stat.2.2.2, endPC, BitVec.add_assoc]
    rfl
  have statSP : status.reg 2#5 = (stackRegion s).base + BitVec.ofNat 64 752 := by
    rw [show status.reg 2#5 = _ from stat.2.1, endSP]
    change s.reg 2#5 - 112#64 = s.reg 2#5 - 864#64 + 752#64
    bv_omega
  have copyReads (n : Nat) (p : Addr) (k : Nat) (h : start.mem.canRead p k = true) :
      (runSeedCopy start n).mem.canRead p k = true := by
    induction n with
    | zero => exact h
    | succ n ih =>
      exact (execute_grants seedCopyCycle (runSeedCopy start n) p k).2 ih
  have memReads (p : Addr) (n : Nat) (h : phase.mem.canRead p n = true) :
      status.mem.canRead p n = true := by
    rw [show status.mem = _ from stat.2.2.1, endState, Crypto.RISCV64.memory_advance]
    apply copyReads
    rwa [startMem]
  have restore : SHAUpdateReturnMemory base status := by
    refine ⟨endText.segment placed status_checked.1 rfl, statPC,
      statPC.symm ▸ forwardEven base 192 evenBase (by decide), ?_, ?_, ?_⟩
    · rw [show status.reg 2#5 = _ from stat.2.1, endSP, BitVec.toNat_sub]
      have := c.stackAligned
      change (2^64 - 112 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
      omega
    · rw [statSP]
      exact c.stackRAM.offset (by decide) (by decide)
    · intro j hj
      rw [statSP, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact memReads _ _ (path.keepsRead _ _ (c.stackRead _ (caller_region_contains_offset _ c.stack_valid _
        (by change 752 + j < 864; omega))))
  refine ⟨⟨args, guard, move, placed, seedUpdateReturn_fromMemory restore⟩, byteCount, copy.separate, endSP, ?_, ?_⟩
  · rw [g.pc, endPC, BitVec.add_assoc]
    rfl
  · intro i
    rw [endSP, ← g.stack, ← g.saved i]
    apply read64_eq_of_cells
    intro j
    let p := phase.reg 2#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have onStack : (stackRegion s).Contains p := by
      have atStack : phase.reg 2#5 = (stackRegion s).base + BitVec.ofNat 64 752 := by
        rw [g.stack]
        change s.reg 2#5 - 112#64 = s.reg 2#5 - 864#64 + 752#64
        bv_omega
      change (stackRegion s).Contains (phase.reg 2#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
      rw [atStack, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.stack_valid _ (by change 752 + (8 * i.val + j.val) < 864; have := i.isLt; have := j.isLt; omega)
    change ending.mem.cells p = phase.mem.cells p
    rw [endState, Crypto.RISCV64.memory_advance]
    have h := result.outside p (by
      rw [targetAt]
      exact caller_outside_delta dst dv p
        (fun inside => c.contextStack _ ⟨regionSlice_inside _ _ _ c.context_valid dstFit _ inside, onStack⟩))
    exact h.trans (congrArg (fun m : Arm64.Memory => m.cells p) control.memory)

end Crypto.SHA512Update.RISCV64
