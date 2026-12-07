import Proofs.P256PointLoad.OtherArithmeticPlan

namespace Crypto.P256.PointLoad

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad.ARM64 (Slot SlotOwner SlotValues)

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

structure WorkingMemory where
  locals : Region
  point : Region

structure WorkingMemory.Valid (work : WorkingMemory) : Prop where
  locals : work.locals.Valid
  point : work.point.Valid
  localsSize : work.locals.bytes = 128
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

def WorkingMemory.operand (work : WorkingMemory) (table : Region) : ARM64.Operand → Region
  | .slot slot => work.slot slot
  | .encoding => regionSlice table 72 32
  | .curveCoefficient => regionSlice table 272 32

theorem WorkingMemory.operand_region (work : WorkingMemory) (table : Region) (operand : ARM64.Operand) :
    Region.mk (work.operand table operand).base 32 = work.operand table operand := by
  cases operand <;> rfl

theorem WorkingMemory.Valid.operand {work : WorkingMemory} {table : Region}
    (workValid : work.Valid) (tableValid : table.Valid) (tableSize : table.bytes = 304) (which : ARM64.Operand) :
    (work.operand table which).Valid := by
  cases which with
  | slot slot => exact workValid.slot slot
  | encoding => exact regionSlice_valid _ _ _ tableValid (by rw [tableSize] <;> decide)
  | curveCoefficient => exact regionSlice_valid _ _ _ tableValid (by rw [tableSize] <;> decide)

theorem WorkingMemory.Valid.operand_disjoint {work : WorkingMemory} {table scratch : Region}
    (workValid : work.Valid) (tableValid : table.Valid) (tableSize : table.bytes = 304)
    (localArea : scratch.Disjoint work.locals) (pointArea : scratch.Disjoint work.point)
    (constants : scratch.Disjoint table) (which : ARM64.Operand) :
    scratch.Disjoint (work.operand table which) := by
  cases which with
  | slot slot =>
    have apart : scratch.Disjoint (work.buffer slot.owner) := by
      cases slot.owner
      · exact localArea
      · exact pointArea
    exact disjoint_subsets apart (fun _ h => h) (workValid.slot_inside slot)
  | encoding =>
    exact disjoint_subsets constants (fun _ h => h)
      (regionSlice_inside _ _ _ tableValid (by rw [tableSize] <;> decide))
  | curveCoefficient =>
    exact disjoint_subsets constants (fun _ h => h)
      (regionSlice_inside _ _ _ tableValid (by rw [tableSize] <;> decide))

structure WorkingMemory.Computed (work : WorkingMemory) (memory : Arm64.Memory) (x y : Nat) : Prop where
  xValue : (work.words memory .pointX).value = montgomery x
  yValue : (work.words memory .pointY).value = montgomery y
  zValue : (work.words memory .pointZ).value = montgomery 1
  square : (work.words memory .temporary).value = squareForCheck y
  curve : (work.words memory .localX).value = rhsForCheck x

end Crypto.P256.PointLoad
