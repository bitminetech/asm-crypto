import Proofs.SHA512Block.X86IndexLatch
import Proofs.SHA512Block.RISCV64ScheduleReference

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.Reference.SHA512Block (Block messageSchedule)
open Crypto.SHA512Block.RISCV64 (StoredSchedule wordOffset extendMemorySchedule extendSeedSchedule scheduleValue)

def extendScheduleRun : Nat → Cpu → Cpu
  | 0, s => s
  | n + 1, s => extendScheduleRun n (run scheduleLatch (run scheduleWordCode s))

structure ScheduleLoopView (s out : Cpu) (i n : Nat) : Prop where
  memory : byteView out.mem = extendMemorySchedule n (byteView s.mem) (scheduleCursor s)
  index : out.regs.get .rbp = BitVec.ofNat 64 (i + n)
  stack : out.regs.get .rsp = s.regs.get .rsp
  hash : out.regs.get .rdi = s.regs.get .rdi
  source : out.regs.get .rsi = s.regs.get .rsi
  live : out.ms = none
  pc : out.rip = s.rip + (if n ≠ 0 ∧ i + n = 80 then 83#64 else 0#64)

theorem scheduleCursor_eq (s : Cpu) : scheduleCursor s =
    s.regs.get .rsp + s.regs.get .rbp * 8#64 := by
  simp [scheduleCursor, scheduleEA, Ea.addr, Ea.offset, Scale.toVal, BitVec.mul_comm,
    BitVec.add_comm]

private theorem index_step (i : Nat) :
    BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add]

private theorem index_lt (i : Nat) (h : i ≤ 80) :
    (BitVec.ofNat 64 i < 80#64) ↔ i < 80 := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl

private theorem newCursor (s t : Cpu) (i : Nat)
    (stack : t.regs.get .rsp = s.regs.get .rsp)
    (before : s.regs.get .rbp = BitVec.ofNat 64 i)
    (after : t.regs.get .rbp = BitVec.ofNat 64 (i + 1)) :
    scheduleCursor t = scheduleCursor s + 8#64 := by
  rw [scheduleCursor_eq, scheduleCursor_eq, stack, before, after, ← index_step,
    BitVec.add_mul, BitVec.add_assoc]
  rfl

attribute [local irreducible] run

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem extendScheduleRun_effect (n : Nat) (s : Cpu) (i : Nat)
    (endIndex : i + n ≤ 80) (awake : s.ms = none) (canon : canonical s.rip = true)
    (index : s.regs.get .rbp = BitVec.ofNat 64 i) : ScheduleLoopView s (extendScheduleRun n s) i n := by
  induction n generalizing s i with
  | zero =>
    refine ⟨rfl, ?_, rfl, rfl, rfl, awake, ?_⟩
    · simpa using index
    · simp [extendScheduleRun]
  | succ n ih =>
    let core := run scheduleWordCode s
    let next := run scheduleLatch core
    have body := scheduleWord_effect s awake
    have ctrl := scheduleWordControl s awake
    have src : core.rip = s.rip + 74#64 := ctrl.1
    have target : core.rip + 9#64 + (-83#64) = s.rip := by
      rw [src, BitVec.add_assoc s.rip, BitVec.add_assoc s.rip]
      simp
    have latch := indexLatch_effect core body.2 80#64 (-83#64) (by rw [target]; exact canon)
    change next.regs = _ ∧ next.mem = core.mem ∧ next.ms = none ∧ _ at latch
    have nextRegs : next.regs = core.regs.set .rbp (BitVec.ofNat 64 (i + 1)) := by
      rw [latch.1, ctrl.2.2.1, index, index_step]
    have nextIndex : next.regs.get .rbp = BitVec.ofNat 64 (i + 1) := by rw [nextRegs, Regs.get_set_same]
    have nextStack : next.regs.get .rsp = s.regs.get .rsp := by
      rw [nextRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ GPR.rsp)]
      exact ctrl.2.1
    have nextHash : next.regs.get .rdi = s.regs.get .rdi := by
      rw [nextRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ GPR.rdi)]
      exact ctrl.2.2.2.1
    have nextSource : next.regs.get .rsi = s.regs.get .rsi := by
      rw [nextRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ GPR.rsi)]
      exact ctrl.2.2.2.2
    have nextPC : next.rip = s.rip + (if i + 1 < 80 then 0#64 else 83#64) := by
      have site : next.rip = core.rip + 9#64 +
          (if core.regs.get .rbp + 1#64 < 80#64 then -83#64 else 0#64) := latch.2.2.2
      rw [site, ctrl.2.2.1, index, index_step, src, BitVec.add_assoc s.rip,
        BitVec.add_assoc s.rip]
      simp only [index_lt _ (by omega : i + 1 ≤ 80)]
      split <;> rfl
    have nextMemory : byteView next.mem =
        (byteView s.mem).write64 (scheduleCursor s) (scheduleValue (byteView s.mem) (scheduleCursor s)) := by
      rw [latch.2.1, body.1, byteView_write64]
      simp only [scheduleRead, byteView_read64, scheduleValue]
    change ScheduleLoopView s (extendScheduleRun n next) i (n + 1)
    cases n with
    | zero =>
      refine ⟨nextMemory, ?_, nextStack, nextHash, nextSource, latch.2.2.1, ?_⟩
      · simpa using nextIndex
      · change next.rip = _
        rw [nextPC]
        have edge : i + 1 < 80 ↔ i + 1 ≠ 80 := by omega
        simp [edge]
    | succ n =>
      have again : i + 1 < 80 := by omega
      have atEntry : next.rip = s.rip := by rw [nextPC, if_pos again, BitVec.add_zero]
      have tail := ih next (i + 1) (by omega) latch.2.2.1 (by rw [atEntry]; exact canon) nextIndex
      refine ⟨?_, ?_, tail.stack.trans nextStack, tail.hash.trans nextHash, tail.source.trans nextSource,
        tail.live, ?_⟩
      · rw [tail.memory, nextMemory, newCursor s next i nextStack index nextIndex]
        rfl
      · simpa only [Nat.add_assoc, Nat.add_comm 1 (n + 1)] using tail.index
      · rw [tail.pc, atEntry]
        have same : i + 1 + (n + 1) = i + (n + 1 + 1) := by omega
        simp [same]

theorem schedule80_reference (s : Cpu) (block : Block) (base : BitVec 64)
    (start : scheduleCursor s = base + 128#64) (index : s.regs.get .rbp = 16#64)
    (awake : s.ms = none) (canon : canonical s.rip = true)
    (stored : StoredSchedule (byteView s.mem) base block.toArray) :
    StoredSchedule (byteView (extendScheduleRun 64 s).mem) base (messageSchedule block) := by
  rw [(extendScheduleRun_effect 64 s 16 (by decide) awake canon index).memory, start]
  exact extendSeedSchedule block (byteView s.mem) base stored

end Crypto.SHA512Block.X86_64
