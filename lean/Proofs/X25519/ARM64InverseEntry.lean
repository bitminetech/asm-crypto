import Proofs.X25519.ARM64FinalCalls

namespace Crypto.X25519.Ladder.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (stackRegion)
open Crypto.X25519.Invert.ARM64 (EntryRegions stackRegionOf inputRegionOf outputRegionOf)

theorem inverse_stack_apart {s : Arm64.State} (room : 224 ≤ s.sp.toNat)
    (full : (⟨s.sp, 512⟩ : Region).Valid) (slot : Slot) :
    (stackRegion s.sp 224).Disjoint (slotRegion s.sp slot) := by
  have slotDistance : slot.offset + 32 ≤ 512 := by cases slot <;> decide +kernel
  change s.sp.toNat + 512 ≤ 2 ^ 64 at full
  have start : (s.sp + BitVec.ofNat 64 slot.offset).toNat = s.sp.toNat + slot.offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : slot.offset < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s.sp.toNat + slot.offset < 2 ^ 64)]
  have floor : (s.sp - 224#64).toNat = s.sp.toNat - 224 := by
    rw [BitVec.toNat_sub]
    change (2 ^ 64 - 224 + s.sp.toNat) % 2 ^ 64 = _
    have regroup : 2 ^ 64 - 224 + s.sp.toNat = (s.sp.toNat - 224) + 2 ^ 64 := by omega
    rw [regroup, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := s.sp.isLt; omega)]
  intro p hit
  have below : p.toNat < (s.sp - 224#64).toNat + 224 := hit.1.2
  have above : (s.sp + BitVec.ofNat 64 slot.offset).toNat ≤ p.toNat := hit.2.1
  rw [floor] at below
  rw [start] at above
  omega

private theorem inverse_args (s : Arm64.State) :
    (swapPrepared invertSite s).readReg64 .x0 = s.sp + BitVec.ofNat 64 Slot.temp.offset ∧
    (swapPrepared invertSite s).readReg64 .x1 = s.sp + BitVec.ofNat 64 Slot.z2.offset := by
  let before := runDecoded (planAt invertSite).prepare s
  have arg := ((planAt invertSite).prepare_effect s).1
  change (planAt invertSite).arguments s before at arg
  rw [invert_plan] at arg
  have called := callee_registers invertSite before
  exact ⟨called.2.1.trans arg.1, called.2.2.1.trans arg.2⟩

theorem inverse_entry {base : BitVec 64} {s : Arm64.State}
    (ready : WorkReady base s) (room : 224 ≤ s.sp.toNat) (full : (⟨s.sp, 512⟩ : Region).Valid)
    (stackRead : ∀ p, (stackRegion s.sp 224).Contains p → s.mem.canRead p 1 = true)
    (stackWrite : ∀ p, (stackRegion s.sp 224).Contains p → s.mem.canWrite p 1 = true) :
    EntryRegions (swapPrepared invertSite s) := by
  have stdStack := swapPrepared_stack invertSite s
  have mem := swapPrepared_memory invertSite s
  obtain ⟨destination, source⟩ := inverse_args s
  have stack : stackRegionOf (swapPrepared invertSite s) = stackRegion s.sp 224 := by
    rw [stackRegionOf, stdStack]
  have input : inputRegionOf (swapPrepared invertSite s) = slotRegion s.sp .z2 := by
    rw [inputRegionOf, source]
    rfl
  have output : outputRegionOf (swapPrepared invertSite s) = slotRegion s.sp .temp := by
    rw [outputRegionOf, destination]
    rfl
  refine ⟨by rwa [stdStack], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stdStack]
    have masked : s.sp &&& 15#64 = 0#64 := by
      have bit := ready.aligned
      simpa only [Arm64.State.spAligned, beq_iff_eq] using bit
    have words := congrArg BitVec.toNat masked
    rw [BitVec.toNat_and] at words
    exact (Nat.and_two_pow_sub_one_eq_mod s.sp.toNat 4).symm.trans words
  · rw [input]
    exact slot_valid .z2 full
  · rw [output]
    exact slot_valid .temp full
  · rw [stack, input]
    exact inverse_stack_apart room full .z2
  · rw [stack, output]
    exact inverse_stack_apart room full .temp
  · simpa only [stack, mem] using stackRead
  · simpa only [stack, mem] using stackWrite
  · intro p hit
    rw [input] at hit
    rw [mem]
    exact (slot_byte ready.slots hit).1
  · intro p hit
    rw [output] at hit
    rw [mem]
    exact (slot_byte ready.slots hit).2

end Crypto.X25519.Ladder.ARM64
