import Proofs.X25519.ARM64Caller

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice regionSlice_valid regionSlice_inside)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.X25519.Mul.Standard.ARM64 (scratch StackRead StackWrite)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted)

def Caller.body {base : BitVec 64} (c : Caller base) := pointEntry (prologue c.cpu)

theorem Caller.body_layout {base : BitVec 64} (c : Caller base) :
    c.body.sp = c.cpu.sp - 608#64 ∧ c.body.readReg64 .x20 = c.cpu.readReg64 .x2 := by
  have save := c.start
  have effect := entry_effect (prologue c.cpu) c.entry_grants
  exact ⟨effect.stack.trans save.stack, effect.destination.trans save.destination⟩

private theorem Caller.keeps_source {base : BitVec 64} (c : Caller base) (source : Region)
    (valid : source.Valid) (bytes : source.bytes = 32)
    (separate : (stackAllocation c.cpu).Disjoint source) :
    readWords (prologue c.cpu).mem source.base = readWords c.cpu.mem source.base := by
  apply c.start.keeps_words
  intro j positive
  have declared : (saves c.cpu).Valid := regionSlice_valid _ _ _ c.stack_valid (by change 736 + 96 ≤ 832; decide)
  have away : ¬ (saves c.cpu).Contains (source.base + BitVec.ofNat 64 j) := by
    intro hit
    apply separate _
    refine ⟨regionSlice_inside _ 736 96 c.stack_valid (by change 736 + 96 ≤ 832; decide) _ hit,
      caller_region_contains_offset _ valid _ ?_⟩
    rwa [bytes]
  have outside := caller_outside_delta _ declared _ away
  rw [saved_base] at outside
  exact outside

theorem Caller.replay {base : BitVec 64} (c : Caller base) : EntryReplay base c.cpu :=
  entry_replay c.pc c.live c.top c.start c.entry_grants

private theorem Caller.body_read {base : BitVec 64} (c : Caller base) (p : BitVec 64) (n : Nat)
    (read : c.cpu.mem.canRead p n = true) : c.body.mem.canRead p n = true := by
  obtain ⟨_, save⟩ := c.replay.before
  obtain ⟨_, clamp⟩ := c.replay.scalar
  obtain ⟨_, coordinate⟩ := c.replay.coordinate
  obtain ⟨_, points⟩ := c.replay.points
  exact replay_readable points (checkStraightLine_permitted entry_bytes.2.2.2) p n
    (replay_readable coordinate (checkStraightLine_permitted entry_bytes.2.2.1) p n
      (replay_readable clamp (checkStraightLine_permitted entry_bytes.2.1) p n
        (replay_readable save (checkStraightLine_permitted entry_bytes.1) p n read)))

private theorem Caller.body_write {base : BitVec 64} (c : Caller base) (p : BitVec 64) (n : Nat) :
    c.body.mem.canWrite p n = c.cpu.mem.canWrite p n := by
  obtain ⟨_, save⟩ := c.replay.before
  obtain ⟨_, clamp⟩ := c.replay.scalar
  obtain ⟨_, coordinate⟩ := c.replay.coordinate
  obtain ⟨_, points⟩ := c.replay.points
  have kept a := (replay_mem_permissions points (checkStraightLine_permitted entry_bytes.2.2.2) a).trans
    ((replay_mem_permissions coordinate (checkStraightLine_permitted entry_bytes.2.2.1) a).trans
      ((replay_mem_permissions clamp (checkStraightLine_permitted entry_bytes.2.1) a).trans
        (replay_mem_permissions save (checkStraightLine_permitted entry_bytes.1) a)))
  apply Bool.eq_iff_iff.mpr
  simp only [Caller.body, Arm64.Memory.canWrite, allPerm_true_iff, kept]

private theorem Caller.variable_address {base : BitVec 64} (c : Caller base) (off : Nat) :
    c.body.sp + BitVec.ofNat 64 off = (stackAllocation c.cpu).base + BitVec.ofNat 64 (224 + off) := by
  have address := variable_base c.cpu
  change (stackAllocation c.cpu).base + BitVec.ofNat 64 224 = c.cpu.sp - 608#64 at address
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, address, c.body_layout.1]

private theorem Caller.slot_read {base : BitVec 64} (c : Caller base) (off n : Nat) (fit : off + n ≤ 512) :
    c.body.mem.canRead (c.body.sp + BitVec.ofNat 64 off) n = true := by
  rw [c.variable_address]
  exact c.body_read _ _ (c.stack_read _ _ (by omega))

private theorem Caller.slot_write {base : BitVec 64} (c : Caller base) (off n : Nat) (fit : off + n ≤ 512) :
    c.body.mem.canWrite (c.body.sp + BitVec.ofNat 64 off) n = true := by
  rw [c.variable_address, c.body_write]
  exact c.stack_write _ _ (by omega)

private theorem Caller.mul_address {base : BitVec 64} (c : Caller base) (off : Nat) :
    scratch c.body + BitVec.ofNat 64 off = (stackAllocation c.cpu).base + BitVec.ofNat 64 (160 + off) := by
  have address := congrArg Region.base (multiply_stack c.cpu)
  change (stackAllocation c.cpu).base + BitVec.ofNat 64 160 = c.cpu.sp - 608#64 - 64#64 at address
  rw [scratch, c.body_layout.1, BitVec.ofNat_add, ← BitVec.add_assoc, address]
  rfl

theorem local_slot_fits (slot : Slot) : slot.offset + 32 ≤ 512 := by
  cases slot <;> decide +kernel

private theorem Caller.work_ready {base : BitVec 64} (c : Caller base) : WorkReady base c.body := by
  have keep := c.replay.final
  refine ⟨keep _ c.top, fun job => keep _ (c.bodies job), ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro slot i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have room := local_slot_fits slot
    exact c.slot_read _ _ (by have := i.isLt; omega)
  · intro slot i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have room := local_slot_fits slot
    exact c.slot_write _ _ (by have := i.isLt; omega)
  · unfold Arm64.State.spAligned
    rw [beq_iff_eq, c.body_layout.1]
    exact Crypto.HMACSHA256.ARM64.stack_mask _ (stackRegion_aligned c.cpu.sp 608 c.stackAlignment (by decide)
      (by have := c.allocated; omega))
  · intro i
    change c.body.mem.canRead (scratch c.body + BitVec.ofNat 64 (i.val * 8)) 8 = true
    rw [c.mul_address]
    exact c.body_read _ _ (c.stack_read _ _ (by have := i.isLt; omega))
  · intro i
    change c.body.mem.canWrite (scratch c.body + BitVec.ofNat 64 (i.val * 8)) 8 = true
    rw [c.mul_address, c.body_write]
    exact c.stack_write _ _ (by have := i.isLt; omega)
  · exact (entry_effect _ c.entry_grants).status.trans (c.start.live.trans c.live)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem Caller.body_ready {base : BitVec 64} (c : Caller base) : BodyReady base c.body c.scalar c.coordinate := by
  let saved := prologue c.cpu
  have save := c.start
  have effect := entry_effect saved c.entry_grants
  have available := c.allocated
  have sameStack := c.body_layout.1
  have keep := c.replay.final
  have stack : (⟨saved.sp, 512⟩ : Region).Valid := by
    have slice : localFields c.cpu = (⟨saved.sp, 512⟩ : Region) := by
      change (⟨(localFields c.cpu).base, 512⟩ : Region) = _
      rw [variable_base, save.stack]
      rfl
    exact slice ▸ regionSlice_valid _ _ _ c.stack_valid (by decide : 224 + 512 ≤ 832)
  have scalar : readWords saved.mem (saved.readReg64 .x0) = readWords c.cpu.mem (inputScalar c.cpu).base := by
    rw [show saved.readReg64 .x0 = c.cpu.readReg64 .x0 from save.scalar]
    exact c.keeps_source (inputScalar c.cpu) c.scalarExtent rfl c.stackScalar
  have coordinate : readWords saved.mem (saved.readReg64 .x1) =
      readWords c.cpu.mem (inputCoordinate c.cpu).base := by
    rw [show saved.readReg64 .x1 = c.cpu.readReg64 .x1 from save.coordinate]
    exact c.keeps_source (inputCoordinate c.cpu) c.coordinateExtent rfl c.stackCoordinate
  have entryPC : saved.pc = base + 32 := save.pc.trans (congrArg (· + 32) c.pc)
  have scalarReadable : blockRead c.body.mem saved.sp := by
    intro i
    rw [← effect.stack]
    exact c.slot_read _ _ (by have := i.isLt; omega)
  have swaps : swapCodeLoaded base c.body := keep _ c.swaps
  have initLoop := effect.loop_start entryPC c.work_ready swaps stack scalarReadable
  rw [scalar] at initLoop
  refine ⟨initLoop, ?_, ⟨keep _ c.inverse.caller, keep _ c.inverse.callee, keep _ c.inverse.exponent⟩,
    by rw [sameStack]; exact variable_room c.cpu available, ?_, ?_, ?_, ?_⟩
  · have initialized := effect.initialized
    rw [coordinate] at initialized
    apply initialized
    intro j fit
    rw [show saved.readReg64 .x1 = c.cpu.readReg64 .x1 from save.coordinate, show saved.sp = c.cpu.sp - 608#64 from save.stack]
    have inside := caller_region_contains_offset _ c.coordinateExtent j fit
    have baseEq : (localFields c.cpu).base = c.cpu.sp - 608#64 := variable_base c.cpu
    have subValid := regionSlice_valid (stackAllocation c.cpu) 224 32 c.stack_valid (by change 224 + 32 ≤ 832; decide)
    have subOutside : ¬ (regionSlice (stackAllocation c.cpu) 224 32).Contains
        (c.cpu.readReg64 .x1 + BitVec.ofNat 64 j) := by
      intro hit
      exact c.stackCoordinate _ ⟨regionSlice_inside _ 224 32 c.stack_valid (by change 224 + 32 ≤ 832; decide) _ hit, inside⟩
    have delta := caller_outside_delta _ subValid _ subOutside
    change 32 ≤ ((_ : BitVec 64) - (localFields c.cpu).base).toNat at delta
    rw [baseEq] at delta
    exact delta
  · intro p hit
    rw [sameStack, ← lower_stack] at hit
    exact c.body_read _ _ (c.readStack _ (regionSlice_inside _ 0 224 c.stack_valid (by change 0 + 224 ≤ 832; decide) _ hit))
  · intro p hit
    rw [sameStack, ← lower_stack] at hit
    rw [c.body_write]
    exact c.writeStack _ (regionSlice_inside _ 0 224 c.stack_valid (by change 0 + 224 ≤ 832; decide) _ hit)
  · intro i
    rw [c.body_layout.2, c.body_write]
    exact caller_region_write _ _ c.outputExtent c.writeOutput (i.val * 8) 8 (by change i.val * 8 + 8 ≤ 32; have := i.isLt; omega)
  · intro j range
    dsimp only
    rw [sameStack, c.body_layout.2]
    exact result_outside available c.stackOutput _
      (caller_region_contains_offset _ c.outputExtent j range)

end Crypto.X25519.Ladder.ARM64
