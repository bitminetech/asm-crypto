import Proofs.Secp256k1LiftX.Constants
import Proofs.P256PointLoad.ARMSlots

namespace Crypto.Secp256k1.LiftX

open Crypto.P256.PointLoad (read_written_limbs read_limbs_on kept_limbs)
open Crypto.P256.PointLoad.ARM64 (SlotOwner)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)

inductive Slot where
  | localX | rightSide | localY | temporary | rawOne | zero | pointX | pointY | pointZ
  deriving DecidableEq

def Slot.owner : Slot → SlotOwner
  | .localX | .localY | .rightSide | .temporary | .rawOne | .zero => .stack
  | .pointX | .pointY | .pointZ => .output

def Slot.offset : Slot → Nat
  | .localX | .pointX => 0
  | .rightSide | .pointY => 32
  | .localY | .pointZ => 64
  | .temporary => 96
  | .rawOne => 128
  | .zero => 160

def SlotValues := Slot → Option Nat

def setSlot (known : SlotValues) (target : Slot) (value : Nat) : SlotValues :=
  fun slot => if slot = target then some value else known slot

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

structure WorkingMemory where
  locals : Region
  point : Region

structure WorkingMemory.Valid (work : WorkingMemory) : Prop where
  locals : work.locals.Valid
  point : work.point.Valid
  localsSize : work.locals.bytes = 192
  pointSize : work.point.bytes = 96
  separate : work.locals.Disjoint work.point

def WorkingMemory.buffer (work : WorkingMemory) : SlotOwner → Region
  | .stack => work.locals
  | .output => work.point

def WorkingMemory.slot (work : WorkingMemory) (slot : Slot) : Region :=
  regionSlice (work.buffer slot.owner) slot.offset 32

def WorkingMemory.words (work : WorkingMemory) (memory : Arm64.Memory) (slot : Slot) : Words :=
  readLimbs memory (work.slot slot).base

def WorkingMemory.Holds (work : WorkingMemory) (memory : Arm64.Memory) (known : SlotValues) : Prop :=
  ∀ slot value, known slot = some value → (work.words memory slot).value = value ∧ value < prime

theorem WorkingMemory.Valid.buffer {work : WorkingMemory} (valid : work.Valid) (owner : SlotOwner) :
    (work.buffer owner).Valid := by
  cases owner
  · exact valid.locals
  · exact valid.point

theorem WorkingMemory.Valid.fits {work : WorkingMemory} (valid : work.Valid) (slot : Slot) :
    slot.offset + 32 ≤ (work.buffer slot.owner).bytes := by
  cases slot <;> simp [WorkingMemory.buffer, Slot.owner, Slot.offset, valid.localsSize, valid.pointSize]

theorem WorkingMemory.Valid.slot {work : WorkingMemory} (valid : work.Valid) (slot : Slot) :
    (work.slot slot).Valid :=
  regionSlice_valid _ _ _ (valid.buffer _) (valid.fits slot)

theorem WorkingMemory.Valid.slot_inside {work : WorkingMemory} (valid : work.Valid) (slot : Slot) :
    ∀ p, (work.slot slot).Contains p → (work.buffer slot.owner).Contains p :=
  regionSlice_inside _ _ _ (valid.buffer _) (valid.fits slot)

private theorem slot_geometry (a b : Slot) (owner : a.owner = b.owner) (offset : a.offset = b.offset) :
    a = b := by
  cases a <;> cases b <;> simp_all [Slot.owner, Slot.offset]

private theorem separated_offsets (a b : Slot) (ordered : a.offset < b.offset) : a.offset + 32 ≤ b.offset := by
  cases a <;> cases b <;> simp_all (config := {decide := true}) [Slot.offset]

theorem WorkingMemory.Valid.disjoint {work : WorkingMemory} (valid : work.Valid) {a b : Slot} (distinct : a ≠ b) :
    (work.slot a).Disjoint (work.slot b) := by
  by_cases same : a.owner = b.owner
  · have offsets : a.offset ≠ b.offset := fun equal => distinct (slot_geometry a b same equal)
    rcases lt_or_gt_of_ne offsets with earlier | later
    · unfold WorkingMemory.slot
      rw [same]
      exact regionSlices_disjoint _ _ 32 _ 32 (valid.buffer _) (separated_offsets _ _ earlier) (valid.fits b)
    · have reverse : (work.slot b).Disjoint (work.slot a) := by
        unfold WorkingMemory.slot
        rw [← same]
        exact regionSlices_disjoint _ _ 32 _ 32 (valid.buffer _) (separated_offsets _ _ later) (valid.fits a)
      exact fun p hit => reverse p ⟨hit.2, hit.1⟩
  · have buffers : (work.buffer a.owner).Disjoint (work.buffer b.owner) := by
      cases left : a.owner <;> cases right : b.owner
      · exact (same (left.trans right.symm)).elim
      · exact valid.separate
      · exact fun p hit => valid.separate p ⟨hit.2, hit.1⟩
      · exact (same (left.trans right.symm)).elim
    exact disjoint_subsets buffers (valid.slot_inside a) (valid.slot_inside b)

theorem WorkingMemory.Valid.words_written {work : WorkingMemory} (valid : work.Valid)
    (memory : Arm64.Memory) (destination slot : Slot) (words : Words) :
    work.words (writeLimbs memory (work.slot destination).base words) slot =
      if slot = destination then words else work.words memory slot := by
  by_cases hit : slot = destination
  · subst slot
    exact (read_written_limbs _ _ _).trans (if_pos rfl).symm
  · rw [if_neg hit]
    have kept := kept_limbs memory (work.slot destination) (work.slot slot) words rfl
      (valid.slot destination) (valid.slot slot) (valid.disjoint (Ne.symm hit)) 0 (by change 32 ≤ 32; decide)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using kept

theorem WorkingMemory.Valid.words_preserved {work : WorkingMemory} (valid : work.Valid)
    {left right : Arm64.Memory} (owner : SlotOwner)
    (same : ∀ p, (work.buffer owner).Contains p → left.cells p = right.cells p)
    (slot : Slot) (owned : slot.owner = owner) :
    work.words left slot = work.words right slot := by
  have word := read_limbs_on (valid.slot slot) (fun p inside => same p (owned ▸ valid.slot_inside slot p inside))
    0 (by change 32 ≤ 32; decide)
  simpa only [words, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using word

def initialSlots : SlotValues := fun _ => none

theorem initial_holds (work : WorkingMemory) (memory : Arm64.Memory) : work.Holds memory initialSlots :=
  fun _ _ h => nomatch h

theorem record_word {work : WorkingMemory} (valid : work.Valid) (memory : Arm64.Memory)
    {known : SlotValues} (before : work.Holds memory known) (slotToWrite : Slot)
    (words : Crypto.P256.ModAdd.Words) {value : Nat} (number : words.value = value) (bound : value < prime) :
    work.Holds (Crypto.P256.ModAdd.ARM64.writeLimbs memory (work.slot slotToWrite).base words)
      (setSlot known slotToWrite value) := by
  intro slot measured found
  rw [valid.words_written]
  by_cases hit : slot = slotToWrite
  · simp only [setSlot, if_pos hit, Option.some.injEq] at found
    rw [if_pos hit, number, found]
    exact ⟨rfl, found ▸ bound⟩
  · rw [if_neg hit]
    simp only [setSlot, if_neg hit] at found
    exact before _ _ found

end Crypto.Secp256k1.LiftX
