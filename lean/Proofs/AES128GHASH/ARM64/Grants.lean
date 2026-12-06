import Proofs.AES128GHASH.ARM64.Boundary
import Proofs.AES128GHASH.ARM64.TailCycle
import Proofs.HMACSHA256.RegionSlice

namespace AES128GHASH.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset caller_outside_delta)

theorem SerialInvocation.yWritePair {base : BitVec 64} (call : SerialInvocation base) :
    writePair call.cpu (call.cpu.readReg64 .x0) := by
  have low := caller_region_write _ _ call.stateExtent call.stateWrite 0 8 (by change 0 + 8 ≤ 16; decide)
  have high := caller_region_write _ _ call.stateExtent call.stateWrite 8 8 (by change 8 + 8 ≤ 16; decide)
  exact ⟨by simpa using low, high⟩

theorem SerialInvocation.tail_access {base : BitVec 64} (call : SerialInvocation base) (s : Arm64.State) (n : Nat)
    (mem : s.mem = call.cpu.mem) (stack : s.sp = (scratchRegion call.cpu).base)
    (source : s.readReg64 .x2 = call.cpu.readReg64 .x2 + BitVec.ofNat 64 (16 * n))
    (left : (count s).toNat = (count call.cpu).toNat - 16 * n)
    (nonzero : 0 < (count s).toNat) (short : (count s).toNat < 16) : TailAccess s := by
  have aligned : (scratchRegion call.cpu).base.toNat % 16 = 0 :=
    Crypto.HMACSHA256.stackRegion_aligned _ 16 call.stackAligned (by decide) call.stackAvailable
  have mask : (scratchRegion call.cpu).base &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 4).trans aligned
  have scratchWrite (i w : Nat) (fit : i + w ≤ 16) :
      s.mem.canWrite (s.sp + BitVec.ofNat 64 i) w = true := by
    rw [mem, stack]
    exact caller_region_write _ _ call.stackExtent call.stackWrite i w fit
  have scratchRead (i w : Nat) (fit : i + w ≤ 16) :
      s.mem.canRead (s.sp + BitVec.ofNat 64 i) w = true := by
    rw [mem, stack]
    exact caller_region_read _ _ call.stackExtent call.stackRead i w fit
  have input (i : Nat) (inside : i < (count s).toNat) : (inputRegion call.cpu).Contains
      (s.readReg64 .x2 + BitVec.ofNat 64 i) := by
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_region_contains_offset _ call.inputExtent
    change 16 * n + i < (count call.cpu).toNat
    omega
  refine ⟨?_, nonzero, short, ?_, scratchWrite 8 8 (by decide),
    ⟨?_, scratchRead 8 8 (by decide)⟩, ?_, ?_, ?_⟩
  · unfold Arm64.State.spAligned
    rw [stack]
    exact beq_iff_eq.mpr mask
  · simpa using scratchWrite 0 8 (by decide)
  · simpa using scratchRead 0 8 (by decide)
  · intro i hi
    rw [stack]
    apply caller_outside_delta _ call.stackExtent
    intro belongs
    exact call.stackInput _ ⟨belongs, input i hi⟩
  · intro i hi
    rw [mem]
    exact call.inputRead _ (input i hi)
  · intro i hi
    exact scratchWrite i 1 (by omega)

end AES128GHASH.ARM64
