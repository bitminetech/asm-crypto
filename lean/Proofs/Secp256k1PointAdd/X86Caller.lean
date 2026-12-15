import Proofs.Secp256k1PointAdd.X86Data
import Proofs.Secp256k1PointAdd.X86ExecuteResources
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Secp256k1.PointAdd.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets stackRegion)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants data_grants_of_events pushData writeWord)
open Crypto.P256.PointLoad.X86_64 (Readable Writable permits_read permits_write)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 19000
set_option maxHeartbeats 10000000

def outputBuffer (s : Cpu) : Region := ⟨s.regs.get .rdx, 96⟩
def reserved (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 560
def frameSpan (s : Cpu) : Region := ⟨(reserved s).base, 568⟩
def returnBuffer (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def tableAt (base : Val) : Region := ⟨base + 0xf08#64, 304⟩

structure Invocation (base : Val) (a : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  second : Readable a (secondRegion s)
  separate : (outputBuffer s).Disjoint (inputRegion s)
  separateSecond : (outputBuffer s).Disjoint (secondRegion s)
  inputAligned : (inputRegion s).base.toNat % 8 = 0
  secondAligned : (secondRegion s).base.toNat % 8 = 0
  outputAligned : (outputBuffer s).base.toNat % 8 = 0
  input : Readable a (inputRegion s)
  output : Writable a (outputBuffer s)
  stackRead : Readable a (reserved s)
  stackWrite : Writable a (reserved s)
  returnRead : Readable a (returnBuffer s)
  frameValid : (frameSpan s).Valid
  tableRead : Readable a (tableAt base)
  tableReadonly : ∀ p, (tableAt base).Contains p → ¬a.writable p
  frameInput : (frameSpan s).Disjoint (inputRegion s)
  frameSecond : (frameSpan s).Disjoint (secondRegion s)
  frameOutput : (frameSpan s).Disjoint (outputBuffer s)
  frameTable : (frameSpan s).Disjoint (tableAt base)
  outputTable : (outputBuffer s).Disjoint (tableAt base)
  primeWord : (readLimbs (byteView s.mem) (tableAt base).base).value = prime
  inverseWord : (s.mem.readSize .q ((tableAt base).base + 32#64)).toNat = 0xd838091dd2253531
  coefficientWord : (readLimbs (byteView s.mem) ((tableAt base).base + 272#64)).value = coefficient.raw.val
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  parentImage : loaded image base s
  parentExec : CodeAuthority image base a
  childImage : ∀ k : FieldOp, loaded (fieldImage k) (base + BitVec.ofInt 64 (target k)) s
  childExec : ∀ k : FieldOp, CodeAuthority (fieldImage k) (base + BitVec.ofInt 64 (target k)) a
  targets : ∀ i : CallIndex, canonical (branchTarget base i) = true ∧
    canonical (base + BitVec.ofNat 64 (linkOffset i)) = true

structure CallerWords (base : Val) (s now : Cpu) : Prop where
  part : now.regs.get .rsp = s.regs.get .rsp - 504#64
  output : now.regs.get .rbx = s.regs.get .rdx
  pool : now.regs.get .r15 = (tableAt base).base
  curve : now.regs.get .r14 = (tableAt base).base + 272#64

theorem saved_slice (s : Cpu) : savedRegion s = regionSlice (frameSpan s) 512 56 := by
  unfold savedRegion Crypto.HMACSHA256.X86_64.savedBase frameSpan reserved stackRegion regionSlice
  change Region.mk (s.regs.get .rsp - 48#64) 56 = Region.mk (s.regs.get .rsp - 560#64 + 512#64) 56
  congr 1
  bv_omega

theorem stack_in_frame (s : Cpu) (valid : (frameSpan s).Valid) :
    ∀ p, (reserved s).Contains p → (frameSpan s).Contains p := by
  have shape : reserved s = regionSlice (frameSpan s) 0 560 := by
    simp [frameSpan, regionSlice]
    rfl
  rw [shape]
  exact regionSlice_inside _ _ _ valid (by change _ ≤ 568; decide)

theorem local_slot {base : Val} {s now : Cpu} (view : CallerWords base s now) (j : Slot) (near : j.val ≠ 14) :
    slotRegion now j = regionSlice (reserved s) (56 + 32 * j.val) 32 := by
  unfold slotRegion argumentAddress regionSlice
  rw [if_neg near, view.part, BitVec.ofNat_add]
  change Region.mk (s.regs.get .rsp - 504#64 + BitVec.ofNat 64 (32 * j.val)) 32 =
    Region.mk (s.regs.get .rsp - 560#64 + (56#64 + BitVec.ofNat 64 (32 * j.val))) 32
  congr 1
  bv_omega

theorem coeff_slot {base : Val} {s now : Cpu} (view : CallerWords base s now) (j : Slot) (hit : j.val = 14) :
    slotRegion now j = regionSlice (tableAt base) 272 32 := by
  unfold slotRegion argumentAddress regionSlice
  rw [if_pos hit]
  exact congrArg (fun address => Region.mk address 32) view.curve

theorem scratch_slot {base : Val} {s now : Cpu} (view : CallerWords base s now) :
    callScratch now = regionSlice (reserved s) 0 48 := by
  unfold callScratch
  rw [view.part, BitVec.sub_sub]
  simp [regionSlice, reserved, stackRegion]

theorem child_slot {base : Val} {s now : Cpu} (view : CallerWords base s now) :
    childFrame now = regionSlice (reserved s) 0 56 := by
  unfold childFrame
  rw [scratch_slot view]
  rfl

theorem link_slot {base : Val} {s now : Cpu} (view : CallerWords base s now) :
    callLink now = regionSlice (reserved s) 48 8 := by
  unfold callLink
  rw [view.part, BitVec.sub_sub]
  change Region.mk (s.regs.get .rsp - 512#64) 8 = Region.mk (s.regs.get .rsp - 560#64 + 48#64) 8
  congr 1
  bv_omega

theorem pool_slot {base : Val} {s now : Cpu} (view : CallerWords base s now) :
    modulusRegion now = regionSlice (tableAt base) 0 40 := by
  unfold modulusRegion
  rw [view.pool]
  simp [regionSlice]

theorem slot_within (j : Slot) (near : j.val ≠ 14) : 56 + 32 * j.val + 32 ≤ 504 := by
  have extent := j.isLt
  change j.val < 15 at extent
  omega

private theorem outside_slots {base : Val} {a : Authority} {s now : Cpu}
    (c : Invocation base a s) (view : CallerWords base s now) (off bytes : Nat)
    (endOf : off + bytes ≤ 56) (j : Slot) :
    (regionSlice (reserved s) off bytes).Disjoint (slotRegion now j) := by
  by_cases hit : j.val = 14
  · rw [coeff_slot view j hit]
    exact disjoint_subsets c.frameTable (fun p other => stack_in_frame s c.frameValid p
      (regionSlice_inside _ _ _ c.stackWrite.valid (by change _ ≤ 560; omega) p other))
      (regionSlice_inside _ _ _ c.tableRead.valid (by change _ ≤ 304; decide))
  · rw [local_slot view j hit]
    exact regionSlices_disjoint _ _ _ _ _ c.stackWrite.valid (by omega)
      ((slot_within j hit).trans (by change _ ≤ 560; decide))

private theorem slot_readable {base : Val} {a : Authority} {s now : Cpu}
    (c : Invocation base a s) (view : CallerWords base s now) (j : Slot) : Readable a (slotRegion now j) := by
  by_cases hit : j.val = 14
  · rw [coeff_slot view j hit]
    exact ⟨regionSlice_valid _ _ _ c.tableRead.valid (by change _ ≤ 304; decide), fun p inside =>
      c.tableRead.grant p (regionSlice_inside _ _ _ c.tableRead.valid (by change _ ≤ 304; decide) p inside)⟩
  · rw [local_slot view j hit]
    have fits : 56 + 32 * j.val + 32 ≤ (reserved s).bytes := (slot_within j hit).trans (by change _ ≤ 560; decide)
    exact ⟨regionSlice_valid _ _ _ c.stackRead.valid fits, fun p inside =>
      c.stackRead.grant p (regionSlice_inside _ _ _ c.stackRead.valid fits p inside)⟩

private theorem slot_writable {base : Val} {a : Authority} {s now : Cpu}
    (c : Invocation base a s) (view : CallerWords base s now) (j : Slot) (near : j.val ≠ 14) :
    Writable a (slotRegion now j) := by
  rw [local_slot view j near]
  have fits : 56 + 32 * j.val + 32 ≤ (reserved s).bytes := (slot_within j near).trans (by change _ ≤ 560; decide)
  exact ⟨regionSlice_valid _ _ _ c.stackWrite.valid fits, fun p inside =>
    c.stackWrite.grant p (regionSlice_inside _ _ _ c.stackWrite.valid fits p inside)⟩

private theorem window_grants {base : Val} {a : Authority} {s now : Cpu}
    (c : Invocation base a s) (view : CallerWords base s now) : DataWindows a now := by
  have readScratch : Readable a (callScratch now) := by
    rw [scratch_slot view]
    exact ⟨regionSlice_valid _ _ _ c.stackRead.valid (by change _ ≤ 560; decide), fun p hit =>
      c.stackRead.grant p (regionSlice_inside _ _ _ c.stackRead.valid (by change _ ≤ 560; decide) p hit)⟩
  have writeScratch : Writable a (callScratch now) := by
    rw [scratch_slot view]
    exact ⟨regionSlice_valid _ _ _ c.stackWrite.valid (by change _ ≤ 560; decide), fun p hit =>
      c.stackWrite.grant p (regionSlice_inside _ _ _ c.stackWrite.valid (by change _ ≤ 560; decide) p hit)⟩
  have readLink : Readable a (callLink now) := by
    rw [link_slot view]
    exact ⟨regionSlice_valid _ _ _ c.stackRead.valid (by change _ ≤ 560; decide), fun p hit =>
      c.stackRead.grant p (regionSlice_inside _ _ _ c.stackRead.valid (by change _ ≤ 560; decide) p hit)⟩
  have writeLink : Writable a (callLink now) := by
    rw [link_slot view]
    exact ⟨regionSlice_valid _ _ _ c.stackWrite.valid (by change _ ≤ 560; decide), fun p hit =>
      c.stackWrite.grant p (regionSlice_inside _ _ _ c.stackWrite.valid (by change _ ≤ 560; decide) p hit)⟩
  refine ⟨fun j off width fits => permits_read (slot_readable c view j) off width fits,
    fun j off width near fits => permits_write (slot_writable c view j near) off width fits, ?_,
    fun off fits => permits_read readScratch off 8 fits, fun off fits => permits_write writeScratch off 8 fits, ?_, ?_⟩
  · intro off width fits
    rw [view.pool]
    exact permits_read c.tableRead off width (by change _ ≤ 304; omega)
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      permits_read readLink 0 8 (by change 8 ≤ 8; decide)
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      permits_write writeLink 0 8 (by change 8 ≤ 8; decide)

theorem workspace_resources {base : Val} {a : Authority} {s now : Cpu}
    (c : Invocation base a s) (view : CallerWords base s now)
    (primeWord : (readLimbs (byteView now.mem) (tableAt base).base).value = prime)
    (inverse : (now.mem.readSize .q ((tableAt base).base + 32#64)).toNat = 0xd838091dd2253531)
    (parent : loaded image base now) (child : ∀ k : FieldOp, loaded (fieldImage k) (base + BitVec.ofInt 64 (target k)) now) :
    Resources base a now := by
  have stackTable (p : Val) (hit : (reserved s).Contains p ∧ (tableAt base).Contains p) : False :=
    c.frameTable p ⟨stack_in_frame s c.frameValid p hit.1, hit.2⟩
  have tableInside := regionSlice_inside (tableAt base) 0 40 c.tableRead.valid (by change _ ≤ 304; decide)
  have coeffInside := regionSlice_inside (tableAt base) 272 32 c.tableRead.valid (by change _ ≤ 304; decide)
  have slotInside (j : Slot) (h : j.val ≠ 14) := regionSlice_inside (reserved s) (56 + 32 * j.val) 32
    c.stackRead.valid ((slot_within j h).trans (by change _ ≤ 560; decide))
  have slotSeparate (i j : Slot) (distinct : i ≠ j) : (slotRegion now i).Disjoint (slotRegion now j) := by
    by_cases left : i.val = 14 <;> by_cases right : j.val = 14
    · exact False.elim (distinct (Fin.ext (left.trans right.symm)))
    · rw [coeff_slot view i left, local_slot view j right]
      exact disjoint_subsets (fun p hit => stackTable p ⟨hit.2, hit.1⟩) coeffInside (slotInside j right)
    · rw [local_slot view i left, coeff_slot view j right]
      exact disjoint_subsets stackTable (slotInside i left) coeffInside
    · rw [local_slot view i left, local_slot view j right]
      have order : i.val < j.val ∨ j.val < i.val := by
        have ne : i.val ≠ j.val := fun eq => distinct (Fin.ext eq)
        omega
      rcases order with first | first
      · exact regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by omega)
          ((slot_within j right).trans (by change _ ≤ 560; decide))
      · have rev := regionSlices_disjoint _ _ _ _ _ c.stackRead.valid
          (show 56 + 32 * j.val + 32 ≤ 56 + 32 * i.val by omega)
          ((slot_within i left).trans (by change _ ≤ 560; decide))
        exact fun p hit => rev p ⟨hit.2, hit.1⟩
  refine ⟨⟨fun j => (slot_readable c view j).valid, slotSeparate⟩, window_grants c view,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, parent, c.parentExec, child, c.childExec, c.targets⟩
  · rw [child_slot view]; exact regionSlice_valid _ _ _ c.stackRead.valid (by change _ ≤ 560; decide)
  · rw [scratch_slot view]; exact regionSlice_valid _ _ _ c.stackRead.valid (by change _ ≤ 560; decide)
  · rw [link_slot view]; exact regionSlice_valid _ _ _ c.stackRead.valid (by change _ ≤ 560; decide)
  · intro j; rw [child_slot view]; exact outside_slots c view 0 56 (by decide) j
  · intro j; rw [scratch_slot view]; exact outside_slots c view 0 48 (by decide) j
  · intro j; rw [link_slot view]; exact outside_slots c view 48 8 (by decide) j
  · rw [scratch_slot view, pool_slot view]
    exact disjoint_subsets stackTable (regionSlice_inside _ _ _ c.stackRead.valid (by change _ ≤ 560; decide)) tableInside
  · rw [pool_slot view]; exact regionSlice_valid _ _ _ c.tableRead.valid (by change _ ≤ 304; decide)
  · intro j near; rw [local_slot view j near, pool_slot view]; exact disjoint_subsets stackTable (slotInside j near) tableInside
  · intro p hit; apply c.tableReadonly
    rw [pool_slot view] at hit
    exact tableInside p hit
  · rw [view.pool]; exact primeWord
  · rw [view.pool]; exact inverse

end Crypto.Secp256k1.PointAdd.X86_64
