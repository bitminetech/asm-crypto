import Proofs.X25519.ARM64Prologue
import Proofs.X25519.ARM64FunctionBody

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_valid
  regionSlice_inside frame_base_end)

def stackAllocation (s : Arm64.State) : Region := stackRegion s.sp 832

def localFields (s : Arm64.State) : Region := regionSlice (stackAllocation s) 224 512

def saves (s : Arm64.State) : Region := regionSlice (stackAllocation s) 736 96

def lowerStack (s : Arm64.State) : Region := regionSlice (stackAllocation s) 0 224

def multiplyStack (s : Arm64.State) : Region := regionSlice (stackAllocation s) 160 64

theorem variable_base (s : Arm64.State) : (localFields s).base = s.sp - 608#64 :=
  congrArg Region.base (stackRegion_slice s.sp 832 224 512 (by decide))

theorem saved_base (s : Arm64.State) : (saves s).base = s.sp - 96#64 :=
  congrArg Region.base (stackRegion_slice s.sp 832 736 96 (by decide))

theorem lower_stack (s : Arm64.State) : lowerStack s = stackRegion (s.sp - 608#64) 224 := by
  simp only [lowerStack, stackAllocation, stackRegion, regionSlice, BitVec.add_zero, BitVec.sub_sub]
  rfl

theorem multiply_stack (s : Arm64.State) : multiplyStack s = stackRegion (s.sp - 608#64) 64 := by
  rw [multiplyStack, stackAllocation, stackRegion_slice s.sp 832 160 64 (by decide)]
  unfold stackRegion
  rw [BitVec.sub_sub]
  rfl

theorem variable_slot (s : Arm64.State) (slot : Slot) :
    slotRegion (s.sp - 608#64) slot = regionSlice (stackAllocation s) (224 + slot.offset) 32 := by
  unfold slotRegion Crypto.X25519Cswap.fieldRegion stackAllocation regionSlice stackRegion
  have offset := variable_base s
  change s.sp - BitVec.ofNat 64 832 + BitVec.ofNat 64 224 = _ at offset
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, offset]

theorem variable_room (s : Arm64.State) (allocated : 832 ≤ s.sp.toNat) :
    224 ≤ (s.sp - 608#64).toNat := by
  have frameEnd := frame_base_end s.sp 608 (by omega)
  change (s.sp - 608#64).toNat + 608 = s.sp.toNat at frameEnd
  omega

theorem slots_fit (slot : Slot) : 224 + slot.offset + 32 ≤ 832 := by
  cases slot <;> decide +kernel

theorem allocation_outside {s : Arm64.State}
    (allocated : 832 ≤ s.sp.toNat) (p : BitVec 64) (outside : ¬ (stackAllocation s).Contains p) :
    (∀ slot : Slot, 32 ≤ (p - (s.sp - 608#64 + BitVec.ofNat 64 slot.offset)).toNat) ∧
    64 ≤ (p - (s.sp - 608#64 - 64#64)).toNat ∧
    ¬ (stackRegion (s.sp - 608#64) 224).Contains p ∧
    ¬ (slotRegion (s.sp - 608#64) .temp).Contains p := by
  have valid : (stackAllocation s).Valid := stackRegion_valid s.sp 832 allocated
  have outsideSlice (off len : Nat) (fits : off + len ≤ 832) :
      ¬ (regionSlice (stackAllocation s) off len).Contains p := by
    intro hit
    exact outside (regionSlice_inside _ _ _ valid fits _ hit)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro slot
    have outside : ¬ (slotRegion (s.sp - 608#64) slot).Contains p := by
      rw [variable_slot]
      exact outsideSlice _ _ (slots_fit slot)
    have fit := regionSlice_valid _ _ _ valid (slots_fit slot)
    have val : (slotRegion (s.sp - 608#64) slot).Valid := (variable_slot s slot).symm ▸ fit
    exact caller_outside_delta _ val _ outside
  · have available : 64 ≤ (s.sp - 608#64).toNat := by have := variable_room s allocated; omega
    have outside : ¬ (stackRegion (s.sp - 608#64) 64).Contains p := by
      rw [← multiply_stack]
      exact outsideSlice 160 64 (by decide)
    exact caller_outside_delta _ (stackRegion_valid _ _ available) _ outside
  · rw [← lower_stack]
    exact outsideSlice 0 224 (by decide)
  · rw [variable_slot]
    exact outsideSlice _ _ (slots_fit .temp)

theorem result_outside {s : Arm64.State} {dest : Region}
    (allocated : 832 ≤ s.sp.toNat) (separate : (stackAllocation s).Disjoint dest)
    (p : BitVec 64) (inDest : dest.Contains p) :
    (∀ slot : Slot, 32 ≤ (p - (s.sp - 608#64 + BitVec.ofNat 64 slot.offset)).toNat) ∧
    64 ≤ (p - (s.sp - 608#64 - 64#64)).toNat ∧
    ¬ (stackRegion (s.sp - 608#64) 224).Contains p ∧
    ¬ (slotRegion (s.sp - 608#64) .temp).Contains p :=
  allocation_outside allocated p (fun inside => separate p ⟨inside, inDest⟩)

end Crypto.X25519.Ladder.ARM64
