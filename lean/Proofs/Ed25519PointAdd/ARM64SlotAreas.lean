import Proofs.Ed25519PointAdd.ARM64Capture

namespace Crypto.Ed25519.PointAdd.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices alignedOffset addAligned16)
open Crypto.X25519.Add (fieldRegion)

set_option maxRecDepth 10000

structure StageBoundary {base : Word} (c : Invocation base) (s : State) (i : Cursor) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (callStart i)
  stack : s.sp = c.cpu.sp - 672#64
  out : s.readReg64 .x19 = (outputRegion c.cpu).base
  text : (program base).CodeLoaded s.mem
  child : ∀ op, (childImage base op).CodeLoaded s.mem
  live : s.status = .Running
  stackRead : ∀ p, (stackRegion c.cpu).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion c.cpu).Contains p → s.mem.canWrite p 1 = true
  coefficientRead : ∀ p, (coefficientRegion base).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (outputRegion c.cpu).Contains p → s.mem.canWrite p 1 = true

theorem StageBoundary.localAddress {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) (off : Nat) :
    slotAddress base s (.local off) = (stackRegion c.cpu).base + BitVec.ofNat 64 (64 + off) := by
  unfold slotAddress
  rw [h.stack]
  change c.cpu.sp - 672#64 + BitVec.ofNat 64 off =
    c.cpu.sp - 736#64 + BitVec.ofNat 64 (64 + off)
  rw [BitVec.ofNat_add]
  bv_omega

theorem coefficientAddress (base : Word) (s : State) :
    fieldRegion (slotAddress base s .coefficient) = coefficientRegion base := rfl

theorem StageBoundary.baseAddress {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) : s.pc - BitVec.ofNat 64 (callStart i) = base := by
  rw [h.pc]
  bv_omega

theorem StageBoundary.leftArgument {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) :
    (childEntry i s).readReg64 .x0 = slotAddress base s (stage i).left := by
  simpa only [h.baseAddress] using (arguments i s).left

theorem StageBoundary.rightArgument {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) :
    (childEntry i s).readReg64 .x1 = slotAddress base s (stage i).right := by
  simpa only [h.baseAddress] using (arguments i s).right

theorem StageBoundary.dstArgument {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) :
    (childEntry i s).readReg64 .x2 = slotAddress base s (stage i).dst := by
  simpa only [h.baseAddress] using (arguments i s).dst

theorem StageBoundary.slotExtent {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) :
    (fieldRegion (slotAddress base s slot)).Valid := by
  cases slot with
  | «local» off =>
    have span : off + 32 ≤ 576 := valid.2
    rw [h.localAddress]
    exact slice_valid c.stackValid (by omega : 64 + off + 32 ≤ 736) (by decide)
  | output off =>
    change (fieldRegion (s.readReg64 .x19 + BitVec.ofNat 64 off)).Valid
    rw [h.out]
    exact slice_valid c.outputFits valid.2 (by decide)
  | coefficient => exact c.coefficientFits

theorem StageBoundary.slotInside {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) (privateSlot : slot ≠ .coefficient) (p : Word)
    (inSlot : (fieldRegion (slotAddress base s slot)).Contains p) :
    (borrow base c.cpu).exclusive p := by
  cases slot with
  | «local» off =>
    have span : off + 32 ≤ 576 := valid.2
    rw [h.localAddress] at inSlot
    exact .inl (slice_inside c.stackValid (by omega : (64 + off) + 32 ≤ 736) (by decide) p inSlot)
  | output off =>
    change (fieldRegion (s.readReg64 .x19 + BitVec.ofNat 64 off)).Contains p at inSlot
    rw [h.out] at inSlot
    exact .inr (slice_inside c.outputFits valid.2 (by decide) p inSlot)
  | coefficient => exact (privateSlot rfl).elim

theorem StageBoundary.slotAligned {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) :
      (slotAddress base s slot).toNat % 8 = 0 := by
  have top := beq_iff_eq.mp c.stackAligned
  have mod : c.cpu.sp.toNat % 16 = 0 := by
    have a := congrArg BitVec.toNat top
    rw [BitVec.toNat_and] at a
    change c.cpu.sp.toNat &&& (2^4-1) = 0 at a
    rwa [Nat.and_two_pow_sub_one_eq_mod] at a
  cases slot with
  | «local» off =>
    obtain ⟨align, span⟩ := valid
    rw [h.localAddress]
    have bottom : (stackRegion c.cpu).base.toNat % 8 = 0 := by
      change (c.cpu.sp - 736#64).toNat % 8 = 0
      rw [BitVec.toNat_sub_of_le (show 736#64 ≤ c.cpu.sp from c.stackFits)]
      have fit := c.stackFits
      change (c.cpu.sp.toNat - 736) % 8 = 0
      omega
    exact alignedOffset _ _ bottom (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 64+off < 2^64 by omega)]; omega)
  | output off =>
    obtain ⟨align, span⟩ := valid
    change (s.readReg64 .x19 + BitVec.ofNat 64 off).toNat % 8 = 0
    rw [h.out]
    exact alignedOffset _ _ c.outputAligned (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega)]; omega)
  | coefficient =>
    exact alignedOffset base _ c.codeAligned (by decide)

theorem StageBoundary.localReadable {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) {off : Nat} (valid : (Slot.local off).Valid) (p : Word)
    (inSlot : (fieldRegion (slotAddress base s (.local off))).Contains p) :
    s.mem.canRead p 1 = true := by
  have span : off + 32 ≤ 576 := valid.2
  rw [h.localAddress] at inSlot
  exact h.stackRead p (slice_inside c.stackValid (by omega : 64 + off + 32 ≤ 736) (by decide) p inSlot)

theorem StageBoundary.slotWritable {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) (privateSlot : slot ≠ .coefficient) (p : Word)
    (inSlot : (fieldRegion (slotAddress base s slot)).Contains p) :
    s.mem.canWrite p 1 = true := by
  rcases h.slotInside valid privateSlot p inSlot with stack | output
  · exact h.stackWrite p stack
  · exact h.outputWrite p output

theorem StageBoundary.slotDisjoint {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) {a b : Slot} (va : a.Valid) (vb : b.Valid) (ne : a ≠ b) :
    (fieldRegion (slotAddress base s a)).Disjoint (fieldRegion (slotAddress base s b)) := by
  cases a <;> cases b
  · rename_i x y
    obtain ⟨ax, bx⟩ := va
    obtain ⟨ay, by_⟩ := vb
    have neq : x ≠ y := fun e => ne (congrArg Slot.local e)
    rw [h.localAddress, h.localAddress]
    rcases Nat.lt_or_gt_of_ne neq with lower | upper
    · exact disjointSlices c.stackValid (by omega : (64+x)+32 ≤ 736) (by omega : (64+y)+32 ≤ 736)
        (by decide) (by decide) (by omega)
    · intro p both
      exact disjointSlices c.stackValid (by omega : (64+y)+32 ≤ 736) (by omega : (64+x)+32 ≤ 736)
        (by decide) (by decide) (by omega) p both.symm
  · rename_i x y
    rw [h.localAddress]
    change (slice (stackRegion c.cpu) (64+x) 32).Disjoint
      (fieldRegion (s.readReg64 .x19 + BitVec.ofNat 64 y))
    rw [h.out]
    have lx : x + 32 ≤ 576 := va.2
    intro p both
    exact c.stackOutput p ⟨slice_inside c.stackValid (by omega : (64+x)+32 ≤ 736) (by decide) p both.1,
      slice_inside c.outputFits vb.2 (by decide) p both.2⟩
  · rename_i off
    rw [h.localAddress, coefficientAddress]
    intro p both
    exact c.stackShared p (slice_inside c.stackValid (by change 64 + off + 32 ≤ 736; have := va.2; omega) (by decide) p both.1)
      (.inr (.inr (.inr (.inr both.2))))
  · rename_i x y
    rw [h.localAddress]
    change (fieldRegion (s.readReg64 .x19 + BitVec.ofNat 64 x)).Disjoint
      (slice (stackRegion c.cpu) (64+y) 32)
    rw [h.out]
    have ly : y + 32 ≤ 576 := vb.2
    intro p both
    exact c.stackOutput p ⟨slice_inside c.stackValid (by omega : (64+y)+32 ≤ 736) (by decide) p both.2,
      slice_inside c.outputFits va.2 (by decide) p both.1⟩
  · rename_i x y
    obtain ⟨ax, bx⟩ := va
    obtain ⟨ay, by_⟩ := vb
    have neq : x ≠ y := fun e => ne (congrArg Slot.output e)
    change (fieldRegion (s.readReg64 .x19 + BitVec.ofNat 64 x)).Disjoint
      (fieldRegion (s.readReg64 .x19 + BitVec.ofNat 64 y))
    rw [h.out]
    rcases Nat.lt_or_gt_of_ne neq with lower | upper
    · exact disjointSlices c.outputFits bx by_ (by decide) (by decide) (by omega)
    · intro p both
      exact disjointSlices c.outputFits by_ bx (by decide) (by decide) (by omega) p both.symm
  · rename_i off
    have addr : slotAddress base s (.output off) = (outputRegion c.cpu).base + BitVec.ofNat 64 off := by
      change s.readReg64 .x19 + _ = _
      rw [h.out]
    rw [addr, coefficientAddress]
    intro p both
    exact c.outputShared p (slice_inside c.outputFits va.2 (by decide) p both.1)
      (.inr (.inr (.inr (.inr both.2))))
  · rename_i off
    rw [h.localAddress, coefficientAddress]
    intro p both
    exact c.stackShared p (slice_inside c.stackValid (by change 64 + off + 32 ≤ 736; have := vb.2; omega) (by decide) p both.2)
      (.inr (.inr (.inr (.inr both.1))))
  · rename_i off
    have addr : slotAddress base s (.output off) = (outputRegion c.cpu).base + BitVec.ofNat 64 off := by
      change s.readReg64 .x19 + _ = _
      rw [h.out]
    rw [addr, coefficientAddress]
    intro p both
    exact c.outputShared p (slice_inside c.outputFits vb.2 (by decide) p both.2)
      (.inr (.inr (.inr (.inr both.1))))
  · exact (ne rfl).elim

theorem StageBoundary.scratchAddress {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) :
    s.sp - 64#64 = (stackRegion c.cpu).base := by
  rw [h.stack]
  change c.cpu.sp - 672#64 - 64#64 = c.cpu.sp - 736#64
  bv_omega

theorem StageBoundary.scratchDisjoint {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) :
    (⟨s.sp - 64#64, 64⟩ : Region).Disjoint (fieldRegion (slotAddress base s slot)) := by
  rw [h.scratchAddress]
  have geom : slice (stackRegion c.cpu) 0 64 = (⟨(stackRegion c.cpu).base, 64⟩ : Region) := by
    simp [slice]
  rw [← geom]
  cases slot with
  | «local» off =>
    rw [h.localAddress]
    have room : off + 32 ≤ 576 := valid.2
    exact disjointSlices (lo := 0) c.stackValid (by decide : 0 + 64 ≤ 736)
      (by omega : (64+off)+32 ≤ 736) (by decide) (by decide) (by omega)
  | output off =>
    change (slice (stackRegion c.cpu) 0 64).Disjoint
      (fieldRegion (s.readReg64 .x19 + BitVec.ofNat 64 off))
    rw [h.out]
    intro p both
    exact c.stackOutput p ⟨slice_inside (off := 0) c.stackValid (by decide : 0 + 64 ≤ 736)
      (by decide) p both.1, slice_inside c.outputFits valid.2 (by decide) p both.2⟩

  | coefficient =>
    rw [coefficientAddress]
    intro p both
    exact c.stackShared p (slice_inside (off := 0) c.stackValid (by decide : 0 + 64 ≤ 736)
      (by decide) p both.1) (.inr (.inr (.inr (.inr both.2))))

end Crypto.Ed25519.PointAdd.ARM64
