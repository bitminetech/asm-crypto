import Proofs.SHA512Block.ARM64ScheduleControl
import Proofs.SHA512Block.RISCV64ScheduleReference

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded canRead_write64 canWrite_write64)
open Crypto.Reference.SHA512Block (Block messageSchedule)
open Crypto.SHA512Block.RISCV64 (StoredSchedule wordOffset extendMemorySchedule extendSeedSchedule)

def extendScheduleRun : Nat → Arm64.State → Arm64.State
  | 0, s => s
  | n + 1, s => extendScheduleRun n (runDecoded scheduleIteration s)

structure ScheduleAccess (s : Arm64.State) (count : Nat) : Prop where
  regions : ∀ i : Fin count,
    let cursor := scheduleCursor s + wordOffset i.val
    s.mem.canRead (cursor - 16#64) 8 = true ∧ s.mem.canRead (cursor - 120#64) 8 = true ∧
      s.mem.canRead (cursor - 56#64) 8 = true ∧ s.mem.canRead (cursor - 128#64) 8 = true ∧
      s.mem.canWrite cursor 8 = true

structure ScheduleLoopView (s out : Arm64.State) (count : Nat) : Prop where
  memory : out.mem = extendMemorySchedule count s.mem (scheduleCursor s)
  cursor : scheduleCursor out = scheduleCursor s + wordOffset count
  pc : out.pc = s.pc + (if count = 0 then 0#64 else 64#64)
  countZero : out.readReg64 .x15 = 0#64
  status : out.status = s.status
  frame : SchedulePointers s out

theorem initialAccess (s : Arm64.State) (n : Nat) (h : ScheduleAccess s (n + 1)) : ScheduleGrants s := by
  have entry := h.regions ⟨0, by omega⟩
  simpa [ScheduleGrants, wordOffset] using
    (show ScheduleGrants s from ⟨by simpa [wordOffset] using entry.1,
      by simpa [wordOffset] using entry.2.1, by simpa [wordOffset] using entry.2.2.1,
      by simpa [wordOffset] using entry.2.2.2.1, by simpa [wordOffset] using entry.2.2.2.2⟩)

theorem movedAccess (s t : Arm64.State) (n : Nat) (before : ScheduleAccess s (n + 1))
    (done : ScheduleIterationView s t) : ScheduleAccess t n := by
  constructor
  intro i
  have input := before.regions i.succ
  have destination : scheduleCursor t + wordOffset i.val = scheduleCursor s + wordOffset i.succ.val := by
    rw [done.pointer, BitVec.add_assoc, wordOffset, wordOffset, Fin.val_succ, Nat.mul_succ,
      BitVec.ofNat_add, BitVec.add_comm 8#64]
  dsimp only
  rw [destination, done.word]
  exact ⟨canRead_write64 _ _ _ _ _ input.1,
    canRead_write64 _ _ _ _ _ input.2.1, canRead_write64 _ _ _ _ _ input.2.2.1,
    canRead_write64 _ _ _ _ _ input.2.2.2.1, by simpa only [canWrite_write64] using input.2.2.2.2⟩

private theorem countVal : ∀ i : Fin 64,
    BitVec.ofNat 64 (i.val + 1) - 1#64 = BitVec.ofNat 64 i.val ∧
      (BitVec.ofNat 64 (i.val + 1) = 1#64 ↔ i.val = 0) := by decide +kernel

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
theorem extendScheduleRun_effect (n : Nat) (s : Arm64.State) (bound : n ≤ 64)
    (cnt : s.readReg64 .x15 = BitVec.ofNat 64 n) (access : ScheduleAccess s n) :
    ScheduleLoopView s (extendScheduleRun n s) n := by
  induction n generalizing s with
  | zero => refine ⟨rfl, ?_, ?_, cnt, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩ <;>
      simp [wordOffset, extendScheduleRun]
  | succ n ih =>
    let mid := runDecoded scheduleIteration s
    have one := scheduleIteration_effect s (initialAccess s n access)
    have next : mid.readReg64 .x15 = BitVec.ofNat 64 n := by
      rw [show mid.readReg64 .x15 = _ from one.count, cnt]
      exact (countVal ⟨n, by omega⟩).1
    have remain := ih mid (by omega) next (movedAccess s mid n access one)
    change ScheduleLoopView s (extendScheduleRun n mid) (n + 1)
    refine ⟨?_, ?_, ?_, remain.countZero, remain.status.trans one.status, one.frame.trans remain.frame⟩
    · rw [remain.memory, show mid.mem = _ from one.word, show scheduleCursor mid = _ from one.pointer]
      rfl
    · rw [remain.cursor, show scheduleCursor mid = _ from one.pointer, wordOffset, wordOffset,
        Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 8#64]
    · have obs : (BitVec.ofNat 64 (n + 1) = 1#64 ↔ n = 0) := (countVal ⟨n, by omega⟩).2
      rw [remain.pc, show mid.pc = _ from one.pc, cnt]
      simp only [obs, Nat.succ_ne_zero, if_false, BitVec.add_assoc]
      split <;> rfl

theorem schedule80_reference (s : Arm64.State) (block : Block) (base : BitVec 64)
    (start : scheduleCursor s = base + 128#64) (count : s.readReg64 .x15 = 64#64)
    (access : ScheduleAccess s 64) (stored : StoredSchedule s.mem base block.toArray) :
    StoredSchedule (extendScheduleRun 64 s).mem base (messageSchedule block) := by
  rw [(extendScheduleRun_effect 64 s (by decide) count access).memory, start]
  exact extendSeedSchedule block s.mem base stored

end Crypto.SHA512Block.ARM64
