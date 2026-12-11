import Proofs.Ed25519PointDouble.X86Capture

namespace Crypto.Ed25519.PointDouble.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices alignedOffset)
open Crypto.X25519.Add (fieldRegion)

set_option maxRecDepth 10000

structure AtIndex {base : Val} (c : Invocation base) (off : Nat) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 off
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64
  out : s.regs.get .rbx = (outputRegion c.cpu).base
  text : loaded instructions base s
  child : ∀ op, loaded (childBytes op) (childBase base op) s
  live : s.ms = none

abbrev StageBoundary {base : Val} (c : Invocation base) (s : Cpu) (i : Cursor) :=
  AtIndex c (callStart i) s

theorem StageBoundary.localAddress {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) (off : Nat) :
    slotAddress s (.local off) = (stackRegion c.cpu).base + BitVec.ofNat 64 (80 + off) := by
  unfold slotAddress
  rw [h.stack]
  change c.cpu.regs.get .rsp - 440#64 + BitVec.ofNat 64 off =
    c.cpu.regs.get .rsp - 520#64 + BitVec.ofNat 64 (80 + off)
  rw [BitVec.ofNat_add]
  bv_omega

theorem StageBoundary.slotExtent {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) :
    (fieldRegion (slotAddress s slot)).Valid := by
  cases slot with
  | «local» off =>
    have span : off + 32 ≤ 384 := valid.2
    rw [h.localAddress]
    exact slice_valid c.stackValid (by omega : 80 + off + 32 ≤ 520) (by decide)
  | output off =>
    change (fieldRegion (s.regs.get .rbx + BitVec.ofNat 64 off)).Valid
    rw [h.out]
    exact slice_valid c.outputFits valid.2 (by decide)

theorem StageBoundary.slotInside {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) (p : Val)
    (inSlot : (fieldRegion (slotAddress s slot)).Contains p) :
    (borrow base c.cpu).exclusive p := by
  cases slot with
  | «local» off =>
    have span : off + 32 ≤ 384 := valid.2
    rw [h.localAddress] at inSlot
    exact .inl (slice_inside c.stackValid (by omega : (80 + off) + 32 ≤ 520) (by decide) p inSlot)
  | output off =>
    change (fieldRegion (s.regs.get .rbx + BitVec.ofNat 64 off)).Contains p at inSlot
    rw [h.out] at inSlot
    exact .inr (slice_inside c.outputFits valid.2 (by decide) p inSlot)

theorem StageBoundary.slotAligned {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) :
      (slotAddress s slot).toNat % 8 = 0 := by
  have mod := c.stackAligned
  cases slot with
  | «local» off =>
    obtain ⟨align, span⟩ := valid
    rw [h.localAddress]
    have bottom : (stackRegion c.cpu).base.toNat % 8 = 0 := by
      change (c.cpu.regs.get .rsp - 520#64).toNat % 8 = 0
      rw [BitVec.toNat_sub_of_le (show 520#64 ≤ c.cpu.regs.get .rsp from c.stackFits)]
      have fit := c.stackFits
      change ((c.cpu.regs.get .rsp).toNat - 520) % 8 = 0
      omega
    exact alignedOffset _ _ bottom (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 80+off < 2^64 by omega)]; omega)
  | output off =>
    obtain ⟨align, span⟩ := valid
    change (s.regs.get .rbx + BitVec.ofNat 64 off).toNat % 8 = 0
    rw [h.out]
    exact alignedOffset _ _ c.outputAligned (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega)]; omega)

theorem StageBoundary.localReadable {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) {off : Nat} (valid : (Slot.local off).Valid) (p : Val)
    (inSlot : (fieldRegion (slotAddress s (.local off))).Contains p) :
    c.auth.readable p := by
  have span : off + 32 ≤ 384 := valid.2
  rw [h.localAddress] at inSlot
  exact c.stackRead p (slice_inside c.stackValid (by omega : 80 + off + 32 ≤ 520) (by decide) p inSlot)

theorem StageBoundary.slotWritable {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) (p : Val)
    (inSlot : (fieldRegion (slotAddress s slot)).Contains p) :
    c.auth.writable p := by
  rcases h.slotInside valid p inSlot with stack | output
  · exact c.stackWrite p stack
  · exact c.outputWrite p output

theorem StageBoundary.slotDisjoint {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) {a b : Slot} (va : a.Valid) (vb : b.Valid) (ne : a ≠ b) :
    (fieldRegion (slotAddress s a)).Disjoint (fieldRegion (slotAddress s b)) := by
  cases a <;> cases b
  · rename_i x y
    obtain ⟨ax, bx⟩ := va
    obtain ⟨ay, by_⟩ := vb
    have neq : x ≠ y := fun e => ne (congrArg Slot.local e)
    rw [h.localAddress, h.localAddress]
    rcases Nat.lt_or_gt_of_ne neq with lower | upper
    · exact disjointSlices c.stackValid (by omega : (80+x)+32 ≤ 520) (by omega : (80+y)+32 ≤ 520)
        (by decide) (by decide) (by omega)
    · intro p both
      exact disjointSlices c.stackValid (by omega : (80+y)+32 ≤ 520) (by omega : (80+x)+32 ≤ 520)
        (by decide) (by decide) (by omega) p both.symm
  · rename_i x y
    rw [h.localAddress]
    change (slice (stackRegion c.cpu) (80+x) 32).Disjoint
      (fieldRegion (s.regs.get .rbx + BitVec.ofNat 64 y))
    rw [h.out]
    have lx : x + 32 ≤ 384 := va.2
    intro p both
    exact c.stackOutput p ⟨slice_inside c.stackValid (by omega : (80+x)+32 ≤ 520) (by decide) p both.1,
      slice_inside c.outputFits vb.2 (by decide) p both.2⟩
  · rename_i x y
    rw [h.localAddress]
    change (fieldRegion (s.regs.get .rbx + BitVec.ofNat 64 x)).Disjoint
      (slice (stackRegion c.cpu) (80+y) 32)
    rw [h.out]
    have ly : y + 32 ≤ 384 := vb.2
    intro p both
    exact c.stackOutput p ⟨slice_inside c.stackValid (by omega : (80+y)+32 ≤ 520) (by decide) p both.2,
      slice_inside c.outputFits va.2 (by decide) p both.1⟩
  · rename_i x y
    obtain ⟨ax, bx⟩ := va
    obtain ⟨ay, by_⟩ := vb
    have neq : x ≠ y := fun e => ne (congrArg Slot.output e)
    change (fieldRegion (s.regs.get .rbx + BitVec.ofNat 64 x)).Disjoint
      (fieldRegion (s.regs.get .rbx + BitVec.ofNat 64 y))
    rw [h.out]
    rcases Nat.lt_or_gt_of_ne neq with lower | upper
    · exact disjointSlices c.outputFits bx by_ (by decide) (by decide) (by omega)
    · intro p both
      exact disjointSlices c.outputFits by_ bx (by decide) (by decide) (by omega) p both.symm

theorem StageBoundary.scratchAddress {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) :
    s.regs.get .rsp - 80#64 = (stackRegion c.cpu).base := by
  rw [h.stack]
  change c.cpu.regs.get .rsp - 440#64 - 80#64 = c.cpu.regs.get .rsp - 520#64
  bv_omega

theorem StageBoundary.scratchDisjoint {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) :
    (⟨s.regs.get .rsp - 80#64, 80⟩ : Region).Disjoint (fieldRegion (slotAddress s slot)) := by
  rw [h.scratchAddress]
  have geom : slice (stackRegion c.cpu) 0 80 = (⟨(stackRegion c.cpu).base, 80⟩ : Region) := by
    simp [slice]
  rw [← geom]
  cases slot with
  | «local» off =>
    rw [h.localAddress]
    have room : off + 32 ≤ 384 := valid.2
    exact disjointSlices (lo := 0) c.stackValid (by decide : 0 + 80 ≤ 520)
      (by omega : (80+off)+32 ≤ 520) (by decide) (by decide) (by omega)
  | output off =>
    change (slice (stackRegion c.cpu) 0 80).Disjoint
      (fieldRegion (s.regs.get .rbx + BitVec.ofNat 64 off))
    rw [h.out]
    intro p both
    exact c.stackOutput p ⟨slice_inside (off := 0) c.stackValid (by decide : 0 + 80 ≤ 520)
      (by decide) p both.1, slice_inside c.outputFits valid.2 (by decide) p both.2⟩

end Crypto.Ed25519.PointDouble.X86_64
