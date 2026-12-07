import Proofs.P256PointLoad.ARMParsed

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 15500
set_option maxHeartbeats 9000000

inductive Slot where
  | localX | localY | rightSide | temporary | pointX | pointY | pointZ
  deriving DecidableEq

inductive SlotOwner where
  | stack | output
  deriving DecidableEq

def Slot.owner : Slot → SlotOwner
  | .localX | .localY | .rightSide | .temporary => .stack
  | .pointX | .pointY | .pointZ => .output

def Slot.offset : Slot → Nat
  | .localX | .pointX => 0
  | .localY | .pointY => 32
  | .rightSide | .pointZ => 64
  | .temporary => 96

def Slot.argument (slot : Slot) : FieldAddress :=
  match slot.owner with
  | .stack => .stack (BitVec.ofNat 12 slot.offset)
  | .output => .output (BitVec.ofNat 12 slot.offset)

def slotBuffer (s : State) : SlotOwner → Region
  | .stack => localsRegion s
  | .output => resultRegion s

def slotArea (s : State) (slot : Slot) : Region := regionSlice (slotBuffer s slot.owner) slot.offset 32

def slotWords (s : State) (slot : Slot) : Words := readLimbs s.mem (slotArea s slot).base

private theorem offset_fits (s : State) (slot : Slot) : slot.offset + 32 ≤ (slotBuffer s slot.owner).bytes := by
  cases slot
  · exact (by decide : 0 + 32 ≤ 128)
  · exact (by decide : 32 + 32 ≤ 128)
  · exact (by decide : 64 + 32 ≤ 128)
  · exact (by decide : 96 + 32 ≤ 128)
  · exact (by decide : 0 + 32 ≤ 96)
  · exact (by decide : 32 + 32 ≤ 96)
  · exact (by decide : 64 + 32 ≤ 96)

private theorem buffer_valid {base : BitVec 64} {c : Invocation base} {s : State} (state : Engine c s)
    (placement : SlotOwner) : (slotBuffer s placement).Valid := by
  cases placement
  · exact state.work.localsWrite.valid
  · exact state.work.resultWrite.valid

private theorem slot_valid {base : BitVec 64} {c : Invocation base} {s : State} (state : Engine c s) (slot : Slot) :
    (slotArea s slot).Valid := regionSlice_valid _ _ _ (buffer_valid state slot.owner) (offset_fits s slot)

theorem slot_address (s : State) (slot : Slot) : (slotArea s slot).base = argumentAt s slot.argument := by
  cases slot <;> rfl

private theorem buffer_separation {base : BitVec 64} {c : Invocation base} {s : State}
    (state : Engine c s) : (localsRegion s).Disjoint (resultRegion s) := by
  have stack : localsRegion s = regionSlice (stackAt c.cpu) 0 128 := by
    simp [localsRegion, regionSlice, state.stack]
  have point : resultRegion s = outputAt c.cpu := by
    simp [resultRegion, state.output, outputAt]
  rw [stack, point]
  exact disjoint_subsets c.stackOutput
    (regionSlice_inside _ 0 128 c.localWrites.valid (by change 0 + 128 ≤ 224; decide)) (fun _ h => h)

private theorem slot_geometry (a b : Slot) (base : a.owner = b.owner) (offset : a.offset = b.offset) : a = b := by
  cases a <;> cases b <;> simp_all [Slot.owner, Slot.offset]

private theorem slot_separation {base : BitVec 64} {c : Invocation base} {s : State} (state : Engine c s)
    {a b : Slot} (different : a ≠ b) : (slotArea s a).Disjoint (slotArea s b) := by
  by_cases same : a.owner = b.owner
  · have shifted : a.offset ≠ b.offset := fun eq => different (slot_geometry a b same eq)
    have spaced (i j : Slot) : i.offset < j.offset → i.offset + 32 ≤ j.offset := by
      cases i <;> cases j <;> simp (config := {decide := true}) [Slot.offset]
    rcases lt_or_gt_of_ne shifted with lt | gt
    · unfold slotArea
      rw [same]
      exact regionSlices_disjoint _ _ 32 _ 32 (buffer_valid state _) (spaced _ _ lt) (offset_fits s b)
    · intro ptr overlap
      have wrong : (slotArea s b).Disjoint (slotArea s a) := by
        unfold slotArea
        rw [← same]
        exact regionSlices_disjoint _ _ 32 _ 32 (buffer_valid state _) (spaced _ _ gt) (offset_fits s a)
      exact wrong _ ⟨overlap.2, overlap.1⟩
  · have apart : (slotBuffer s a.owner).Disjoint (slotBuffer s b.owner) := by
      cases left : a.owner <;> cases right : b.owner
      · exact (same (left.trans right.symm)).elim
      · exact buffer_separation state
      · exact fun p hit => buffer_separation state p ⟨hit.2, hit.1⟩
      · exact (same (left.trans right.symm)).elim
    exact disjoint_subsets apart
      (regionSlice_inside _ _ _ (buffer_valid state a.owner) (offset_fits s a))
      (regionSlice_inside _ _ _ (buffer_valid state b.owner) (offset_fits s b))

theorem slot_after_write {base : BitVec 64} {c : Invocation base} {s t : State}
    (engine : Engine c s) (preserved : EngineRegisters s t) (target slot : Slot) (word : Words)
    (store : t.mem = Crypto.P256.ModAdd.ARM64.writeLimbs s.mem (argumentAt s target.argument) word) :
    (slotWords t slot).value = if slot = target then word.value else (slotWords s slot).value := by
  have sameAddr : (slotArea t slot).base = (slotArea s slot).base := by
    cases slot <;> simp [slotArea, regionSlice, slotBuffer, localsRegion, resultRegion, Slot.owner, preserved.stack, preserved.output]
  unfold slotWords
  rw [sameAddr, store, ← slot_address]
  by_cases hit : slot = target
  · subst slot
    simp only [if_true, read_written_limbs]
  · rw [if_neg hit]
    apply congrArg Words.value
    have keep := kept_limbs s.mem (slotArea s target) (slotArea s slot) word rfl
      (slot_valid engine target) (slot_valid engine slot) (slot_separation engine (Ne.symm hit)) 0
      (by change 0 + 32 ≤ 32; decide)
    simpa using keep

end Crypto.P256.PointLoad.ARM64
