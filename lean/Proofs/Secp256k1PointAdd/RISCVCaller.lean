import Proofs.Secp256k1PointAdd.RISCVData
import Proofs.HMACSHA256.RegionSlice
import Proofs.P256PointLoad.ARMResources

namespace Crypto.Secp256k1.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets
  stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned)
open Crypto.Poly1305.RISCV64 (DataGrants CodeGrants loaded callerEnter callerLeave aligned_add
  data_grants_of_events)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (FieldOp Readable Writable)

set_option maxRecDepth 20000
set_option maxHeartbeats 9500000

def inputBuffer (s : CPU) : Region := ⟨s.reg 10#5, 96⟩
def secondBuffer (s : CPU) : Region := ⟨s.reg 11#5, 96⟩

def outputBuffer (s : CPU) : Region := ⟨s.reg 12#5, 96⟩
def reserved (s : CPU) : Region := stackRegion (s.reg 2#5) 592
def tableAt (base : Addr) : Region := ⟨base + 0xc38#64, 304⟩

structure Invocation (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  stackAvailable : 592 ≤ (s.reg 2#5).toNat
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  inputAligned : (inputBuffer s).base.toNat % 8 = 0
  secondAligned : (secondBuffer s).base.toNat % 8 = 0
  outputAligned : (outputBuffer s).base.toNat % 8 = 0
  literalAligned : (tableAt base).base.toNat % 8 = 0
  input : Readable s.mem (inputBuffer s)
  second : Readable s.mem (secondBuffer s)
  output : Writable s.mem (outputBuffer s)
  stackRead : Readable s.mem (reserved s)
  stackWrite : Writable s.mem (reserved s)
  tableRead : Readable s.mem (tableAt base)
  separate : (outputBuffer s).Disjoint (inputBuffer s)
  separateSecond : (outputBuffer s).Disjoint (secondBuffer s)
  stackInput : (reserved s).Disjoint (inputBuffer s)
  stackSecond : (reserved s).Disjoint (secondBuffer s)
  stackOutput : (reserved s).Disjoint (outputBuffer s)
  stackTable : (reserved s).Disjoint (tableAt base)
  outputTable : (outputBuffer s).Disjoint (tableAt base)
  primeWord : (readLimbs s.mem (tableAt base).base).value = prime
  inverseWord : (s.mem.read64 ((tableAt base).base + 32#64)).toNat = 0xd838091dd2253531
  coefficientWord : (readLimbs s.mem ((tableAt base).base + 272#64)).value = coefficient.raw.val
  parentImage : loaded image base s
  parentExec : CodeGrants image base s
  childImage : ∀ k : FieldOp, loaded (fieldImage k)
    (base + BitVec.ofInt 64 (target k)) s
  childExec : ∀ k : FieldOp, CodeGrants (fieldImage k)
    (base + BitVec.ofInt 64 (target k)) s

structure CallerWords (base : Addr) (s now : CPU) : Prop where
  part : now.reg 2#5 = s.reg 2#5 - 560#64
  point : now.reg 9#5 = s.reg 12#5
  pool : now.reg 27#5 = (tableAt base).base
  curve : now.reg 26#5 = (tableAt base).base + 272#64
  output : Writable now.mem (outputBuffer s)
  stackRead : Readable now.mem (reserved s)
  stackWrite : Writable now.mem (reserved s)
  tableRead : Readable now.mem (tableAt base)
  primeWord : (readLimbs now.mem (tableAt base).base).value = prime
  inverseWord : (now.mem.read64 ((tableAt base).base + 32#64)).toNat = 0xd838091dd2253531
  coefficientWord : (readLimbs now.mem ((tableAt base).base + 272#64)).value = coefficient.raw.val
  parentImage : loaded image base now
  parentExec : CodeGrants image base now
  childImage : ∀ k : FieldOp, loaded (fieldImage k)
    (base + BitVec.ofInt 64 (target k)) now
  childExec : ∀ k : FieldOp, CodeGrants (fieldImage k)
    (base + BitVec.ofInt 64 (target k)) now

theorem read64_granted (mem : Arm64.Memory) (span : Region) (permission : Readable mem span)
    (aligned : span.base.toNat % 8 = 0) (offset : Nat) (atWord : offset % 8 = 0)
    (fits : offset + 8 ≤ span.bytes) :
    (Access.read (span.base + BitVec.ofNat 64 offset) .double).permitted mem = true := by
  have delta : (BitVec.ofNat 64 offset).toNat % 8 = 0 := by rw [BitVec.toNat_ofNat]; omega
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (aligned_add _ _ aligned delta),
    caller_region_read _ _ permission.valid permission.read offset 8 fits⟩

theorem write64_granted (mem : Arm64.Memory) (span : Region) (permission : Writable mem span)
    (aligned : span.base.toNat % 8 = 0) (offset : Nat) (atWord : offset % 8 = 0)
    (fits : offset + 8 ≤ span.bytes) :
    (Access.write (span.base + BitVec.ofNat 64 offset) .double).permitted mem = true := by
  have delta : (BitVec.ofNat 64 offset).toNat % 8 = 0 := by rw [BitVec.toNat_ofNat]; omega
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (aligned_add _ _ aligned delta),
    caller_region_write _ _ permission.valid permission.write offset 8 fits⟩

theorem Invocation.frame_aligned {base : Addr} {s : CPU} (c : Invocation base s) :
    (reserved s).base.toNat % 8 = 0 := by
  have exact16 := stackRegion_aligned (s.reg 2#5) 592 c.stackAligned (by decide) c.stackAvailable
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_of_mod_eq_zero exact16))

theorem frame_addr (s : CPU) (off : Nat) :
    s.reg 2#5 - 560#64 + BitVec.ofNat 64 off = (reserved s).base + BitVec.ofNat 64 (32 + off) := by
  rw [BitVec.ofNat_add]
  change s.reg 2#5 - 560#64 + BitVec.ofNat 64 off =
    s.reg 2#5 - 592#64 + (32#64 + BitVec.ofNat 64 off)
  bv_omega

theorem save_grants {base : Addr} {s : CPU} (c : Invocation base s) :
    DataGrants (enterCode ++ setup) s := by
  apply data_grants_of_events
  rw [open_data]
  intro access member
  obtain ⟨slot, onFrame, rfl⟩ := List.mem_map.mp member
  rw [frame_addr]
  have index : ∀ j ∈ frameSlots, j.index < 13 := by decide +kernel
  have bound := index slot onFrame
  exact write64_granted s.mem (reserved s) c.stackWrite c.frame_aligned _ (by omega) (by change _ ≤ 592; omega)

theorem local_slot {base : Addr} {s now : CPU} (view : CallerWords base s now)
    (j : Slot) (near : j.val ≠ 14) : slotRegion now j = regionSlice (reserved s) (32 + 32 * j.val) 32 := by
  unfold slotRegion argumentAddress regionSlice
  rw [if_neg near]
  have stack : now.reg 2 = s.reg 2#5 - 560#64 := view.part
  rw [stack, frame_addr]

private theorem coeff_slot {base : Addr} {s now : CPU} (view : CallerWords base s now)
    (j : Slot) (hit : j.val = 14) : slotRegion now j = regionSlice (tableAt base) 272 32 := by
  unfold slotRegion argumentAddress regionSlice
  rw [if_pos hit]
  exact congrArg (fun address => Region.mk address 32) view.curve

theorem scratch_slot {base : Addr} {s now : CPU} (view : CallerWords base s now) :
    scratch now = regionSlice (reserved s) 0 32 := by
  unfold scratch
  have stack : now.reg 2 = s.reg 2#5 - 560#64 := view.part
  rw [stack, BitVec.sub_sub]
  simp [regionSlice, reserved, stackRegion]

private theorem pool_slot {base : Addr} {s now : CPU} (view : CallerWords base s now) :
    modulusRegion now = regionSlice (tableAt base) 0 40 := by
  unfold modulusRegion
  have pool : now.reg 27 = (tableAt base).base := view.pool
  rw [pool]
  simp [regionSlice]

theorem slot_within (j : Slot) (h : j.val ≠ 14) : 32 + 32 * j.val + 32 ≤ 480 := by
  have extent := j.isLt
  change j.val < 15 at extent
  omega

theorem workspace_resources {base : Addr} {s now : CPU}
    (c : Invocation base s) (view : CallerWords base s now) : Resources base now := by
  have poolReg : now.reg 27 = (tableAt base).base := view.pool
  have slotStable (j : Slot) (h : j.val ≠ 14) :=
    regionSlice_inside (reserved s) (32 + 32 * j.val) 32 c.stackRead.valid
      (show 32 + 32 * j.val + 32 ≤ (reserved s).bytes from (slot_within j h).trans (by change 480 ≤ 592; decide))
  have scratchStable := regionSlice_inside (reserved s) 0 32 c.stackRead.valid (by change _ ≤ 592; decide)
  have tableStable := regionSlice_inside (tableAt base) 0 40 c.tableRead.valid (by change _ ≤ 304; decide)
  have coefficientStable := regionSlice_inside (tableAt base) 272 32 c.tableRead.valid (by change _ ≤ 304; decide)
  have valid (j : Slot) : (slotRegion now j).Valid := by
    by_cases hit : j.val = 14
    · rw [coeff_slot view j hit]
      exact regionSlice_valid _ _ _ c.tableRead.valid (by change _ ≤ 304; decide)
    · rw [local_slot view j hit]
      exact regionSlice_valid _ _ _ c.stackRead.valid ((slot_within j hit).trans (by change 480 ≤ 592; decide))
  have apart (i j : Slot) (distinct : i ≠ j) : (slotRegion now i).Disjoint (slotRegion now j) := by
    by_cases a : i.val = 14 <;> by_cases b : j.val = 14
    · exact False.elim (distinct (Fin.ext (a.trans b.symm)))
    · rw [coeff_slot view i a, local_slot view j b]
      exact disjoint_subsets (fun _ k => c.stackTable _ ⟨k.2, k.1⟩) coefficientStable (slotStable j b)
    · rw [local_slot view i a, coeff_slot view j b]
      exact disjoint_subsets c.stackTable (slotStable i a) coefficientStable
    · rw [local_slot view i a, local_slot view j b]
      have order : i.val < j.val ∨ j.val < i.val := by
        have ne : i.val ≠ j.val := fun same => distinct (Fin.ext same)
        omega
      rcases order with h | h
      · exact regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by omega) ((slot_within j b).trans (by change 480 ≤ 592; decide))
      · have reverse := regionSlices_disjoint _ _ _ _ _ c.stackRead.valid
          (show 32 + 32 * j.val + 32 ≤ 32 + 32 * i.val by omega) ((slot_within i a).trans (by change 480 ≤ 592; decide))
        exact fun p pair => reverse p ⟨pair.2, pair.1⟩
  refine ⟨⟨valid, apart⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    view.parentImage, view.parentExec, view.childImage, view.childExec⟩
  · intro slot off aligned fits
    change (Access.read ((slotRegion now slot).base + BitVec.ofNat 64 off) .double).permitted now.mem = true
    by_cases h : slot.val = 14
    · rw [coeff_slot view slot h]
      change (Access.read ((tableAt base).base + BitVec.ofNat 64 272 + BitVec.ofNat 64 off) .double).permitted _ = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact read64_granted _ _ view.tableRead c.literalAligned _ (by omega) (by change _ ≤ 304; omega)
    · rw [local_slot view slot h]
      change (Access.read ((reserved s).base + BitVec.ofNat 64 (32 + 32 * slot.val) + BitVec.ofNat 64 off)
        .double).permitted _ = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have bound := slot_within slot h
      exact read64_granted _ _ view.stackRead c.frame_aligned _ (by omega) (by change _ ≤ 592; omega)
  · intro slot off h aligned fits
    change (Access.write ((slotRegion now slot).base + BitVec.ofNat 64 off) .double).permitted now.mem = true
    rw [local_slot view slot h]
    change (Access.write ((reserved s).base + BitVec.ofNat 64 (32 + 32 * slot.val) + BitVec.ofNat 64 off)
      .double).permitted _ = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have bound := slot_within slot h
    exact write64_granted _ _ view.stackWrite c.frame_aligned _ (by omega) (by change _ ≤ 592; omega)
  · intro off aligned fits
    rw [poolReg]
    exact read64_granted _ _ view.tableRead c.literalAligned _ aligned (by change _ ≤ 304; omega)
  · intro off aligned fits
    rw [scratch_slot view]
    simpa [regionSlice] using read64_granted _ _ view.stackRead c.frame_aligned off aligned (by change _ ≤ 592; omega)
  · intro off aligned fits
    rw [scratch_slot view]
    simpa [regionSlice] using write64_granted _ _ view.stackWrite c.frame_aligned off aligned (by change _ ≤ 592; omega)
  · rw [scratch_slot view]
    exact regionSlice_valid _ _ _ c.stackRead.valid (by change _ ≤ 592; decide)
  · intro j
    rw [scratch_slot view]
    by_cases h : j.val = 14
    · rw [coeff_slot view j h]
      exact disjoint_subsets c.stackTable scratchStable coefficientStable
    · rw [local_slot view j h]
      exact regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by omega) ((slot_within j h).trans (by change 480 ≤ 592; decide))
  · rw [scratch_slot view, pool_slot view]
    exact disjoint_subsets c.stackTable scratchStable tableStable
  · rw [pool_slot view]
    exact regionSlice_valid _ _ _ c.tableRead.valid (by change _ ≤ 304; decide)
  · intro j h
    rw [local_slot view j h, pool_slot view]
    exact disjoint_subsets c.stackTable (slotStable j h) tableStable
  · rw [poolReg]; exact view.primeWord
  · rw [poolReg]; exact view.inverseWord

end Crypto.Secp256k1.PointAdd.RISCV64
