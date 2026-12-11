import Proofs.Ed25519PointAdd.RISCV64Dispatch
import Proofs.Ed25519PointEncode.RISCV64FieldAreas

namespace Crypto.Ed25519.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices alignedOffset)
open Crypto.Ed25519.PointEncode.RISCV64 (areaAccess)
open Crypto.Poly1305.RISCV64 (execute reservedStack)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff)

structure StageBoundary {base : Addr} (c : Invocation base) (s : CPU) (i : Cursor) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (callStart i)
  stack : s.reg 2#5 = reservedStack c.cpu 576
  out : s.reg 8#5 = (outputRegion c.cpu).base
  text : CallerText instructions base 502 s
  child : ∀ op, CallerText (childInstructions op) (childBase base op) (childRegion base op).bytes s
  read : ∀ p w, c.cpu.mem.canRead p w = true → s.mem.canRead p w = true
  perms : ∀ p, s.mem.perm p = c.cpu.mem.perm p

theorem StageBoundary.permissions {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) : ScopedPermissions (borrow base c.cpu) s.mem :=
  c.permissions.preserved h.perms

private theorem sameWrite {a b : Arm64.Memory} (h : ∀ p, a.perm p = b.perm p) (p : Addr) (w : Nat) :
    a.canWrite p w = b.canWrite p w := by
  unfold Arm64.Memory.canWrite
  exact Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm h _ p w

theorem StageBoundary.stackArea {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) : ByteArea s (stackRegion c.cpu).base 752 :=
  ⟨c.stack.ram, c.stack.aligned,
    fun j hj => h.read _ _ (c.stack.read j hj),
    fun j hj => (sameWrite h.perms _ _).trans (c.stack.write j hj)⟩

theorem StageBoundary.scratch {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) : ByteArea s (s.reg 2#5 - 64#64) 64 := by
  have scratch := h.stackArea.slice 0 64 (by decide) (by decide) (by decide)
  change ByteArea s ((stackRegion c.cpu).base + 0#64) 64 at scratch
  rw [BitVec.add_zero] at scratch
  have address : s.reg 2#5 - 64#64 = (stackRegion c.cpu).base := by
    rw [h.stack]
    change c.cpu.reg 2#5 - 688#64 - 64#64 = c.cpu.reg 2#5 - 752#64
    bv_omega
  exact address.symm ▸ scratch

theorem StageBoundary.localAddress {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) (off : Nat) :
    SlotAddress base s (.local off) = (stackRegion c.cpu).base + BitVec.ofNat 64 (64 + off) := by
  unfold SlotAddress
  rw [h.stack]
  change c.cpu.reg 2#5 - 688#64 + BitVec.ofNat 64 off =
    c.cpu.reg 2#5 - 752#64 + BitVec.ofNat 64 (64 + off)
  rw [BitVec.ofNat_add]
  bv_omega

theorem StageBoundary.slotExtent {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) :
    RAMWindow (SlotAddress base s slot) 32 ∧ (SlotAddress base s slot).toNat % 8 = 0 := by
  cases slot with
  | «local» off =>
    obtain ⟨align, span⟩ := valid
    rw [h.localAddress]
    have area := h.stackArea.slice (64 + off) 32 (by omega) (by omega) (by decide)
    exact ⟨area.ram, area.aligned⟩
  | output off =>
    obtain ⟨align, span⟩ := valid
    change RAMWindow (s.reg 8#5 + BitVec.ofNat 64 off) 32 ∧
      (s.reg 8#5 + BitVec.ofNat 64 off).toNat % 8 = 0
    rw [h.out]
    exact ⟨c.outputRAM.offset span (by decide), alignedOffset _ _ c.outputAligned (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega)]; omega)⟩

  | coefficient =>
    change RAMWindow (coefficientRegion base).base 32 ∧ (coefficientRegion base).base.toNat % 8 = 0
    exact ⟨c.coefficientRAM, alignedOffset _ _ c.aligned (by decide)⟩

theorem StageBoundary.slotInside {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) (privateSlot : slot ≠ .coefficient) (p : Addr)
    (inSlot : (fieldRegion (SlotAddress base s slot)).Contains p) :
    (borrow base c.cpu).exclusive p := by
  cases slot with
  | «local» off =>
    have span : off + 32 ≤ 576 := valid.2
    rw [h.localAddress] at inSlot
    exact .inl (slice_inside c.stack.ram.noWrap (by omega : (64 + off) + 32 ≤ 752) (by decide) p inSlot)
  | output off =>
    change (fieldRegion (s.reg 8#5 + BitVec.ofNat 64 off)).Contains p at inSlot
    rw [h.out] at inSlot
    exact .inr (slice_inside c.outputRAM.noWrap valid.2 (by decide) p inSlot)

  | coefficient => exact (privateSlot rfl).elim

theorem StageBoundary.localReadable {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) {off : Nat} (valid : (Slot.local off).Valid) (p : Addr)
    (inSlot : (fieldRegion (SlotAddress base s (.local off))).Contains p) :
    s.mem.canRead p 1 = true := by
  obtain ⟨align, span⟩ := valid
  rw [h.localAddress] at inSlot
  have area := h.stackArea.slice (64 + off) 32 (by omega) (by omega) (by decide)
  exact (areaAccess area p inSlot).1

theorem StageBoundary.slotWritable {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) (privateSlot : slot ≠ .coefficient) (p : Addr)
    (inSlot : (fieldRegion (SlotAddress base s slot)).Contains p) :
    s.mem.canWrite p 1 = true := by
  cases slot with
  | «local» off =>
    obtain ⟨align, span⟩ := valid
    rw [h.localAddress] at inSlot
    have area := h.stackArea.slice (64 + off) 32 (by omega) (by omega) (by decide)
    exact (areaAccess area p inSlot).2
  | output off =>
    change (fieldRegion (s.reg 8#5 + BitVec.ofNat 64 off)).Contains p at inSlot
    rw [h.out] at inSlot
    exact (sameWrite h.perms _ _).trans
      (c.outputWrite p (slice_inside c.outputRAM.noWrap valid.2 (by decide) p inSlot))

  | coefficient => exact (privateSlot rfl).elim

theorem StageBoundary.coefficientReadable {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) (p : Addr) (inside : (coefficientRegion base).Contains p) :
    s.mem.canRead p 1 = true := h.read p 1 (c.coefficientRead p inside)

private theorem StageBoundary.slotVsCoefficient {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (v : slot.Valid) (different : slot ≠ .coefficient) :
    (fieldRegion (SlotAddress base s slot)).Disjoint (coefficientRegion base) := by
  intro p pair
  have coeff : shared base c.cpu p := .inr (.inr (.inr (.inr pair.2)))
  exact (h.slotInside v different p pair.1).elim (fun t => c.stackShared p t coeff)
    (fun t => c.outputShared p t coeff)

theorem StageBoundary.slotDisjoint {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) {a b : Slot} (va : a.Valid) (vb : b.Valid) (ne : a ≠ b) :
    (fieldRegion (SlotAddress base s a)).Disjoint (fieldRegion (SlotAddress base s b)) := by
  cases a <;> cases b
  · rename_i x y
    obtain ⟨ax, bx⟩ := va
    obtain ⟨ay, by_⟩ := vb
    have neq : x ≠ y := fun e => ne (congrArg Slot.local e)
    rw [h.localAddress, h.localAddress]
    rcases Nat.lt_or_gt_of_ne neq with lower | upper
    · exact disjointSlices c.stack.ram.noWrap (by omega : (64+x)+32 ≤ 752) (by omega : (64+y)+32 ≤ 752)
        (by decide) (by decide) (by omega)
    · intro p both
      exact disjointSlices c.stack.ram.noWrap (by omega : (64+y)+32 ≤ 752) (by omega : (64+x)+32 ≤ 752)
        (by decide) (by decide) (by omega) p both.symm
  · rename_i x y
    rw [h.localAddress]
    change (slice (stackRegion c.cpu) (64+x) 32).Disjoint
      (fieldRegion (s.reg 8#5 + BitVec.ofNat 64 y))
    rw [h.out]
    have lx : x + 32 ≤ 576 := va.2
    intro p both
    exact c.stackOutput p ⟨slice_inside c.stack.ram.noWrap (by omega : (64+x)+32 ≤ 752) (by decide) p both.1,
      slice_inside c.outputRAM.noWrap vb.2 (by decide) p both.2⟩
  · exact h.slotVsCoefficient va (by intro impossible; cases impossible)
  · rename_i x y
    rw [h.localAddress]
    change (fieldRegion (s.reg 8#5 + BitVec.ofNat 64 x)).Disjoint
      (slice (stackRegion c.cpu) (64+y) 32)
    rw [h.out]
    have ly : y + 32 ≤ 576 := vb.2
    intro p both
    exact c.stackOutput p ⟨slice_inside c.stack.ram.noWrap (by omega : (64+y)+32 ≤ 752) (by decide) p both.2,
      slice_inside c.outputRAM.noWrap va.2 (by decide) p both.1⟩
  · rename_i x y
    obtain ⟨ax, bx⟩ := va
    obtain ⟨ay, by_⟩ := vb
    have neq : x ≠ y := fun e => ne (congrArg Slot.output e)
    change (fieldRegion (s.reg 8#5 + BitVec.ofNat 64 x)).Disjoint
      (fieldRegion (s.reg 8#5 + BitVec.ofNat 64 y))
    rw [h.out]
    rcases Nat.lt_or_gt_of_ne neq with lower | upper
    · exact disjointSlices c.outputRAM.noWrap bx by_ (by decide) (by decide) (by omega)
    · intro p both
      exact disjointSlices c.outputRAM.noWrap by_ bx (by decide) (by decide) (by omega) p both.symm

  · exact h.slotVsCoefficient va (by intro impossible; cases impossible)
  · exact fun p pair => h.slotVsCoefficient vb (by intro impossible; cases impossible) p pair.symm
  · exact fun p pair => h.slotVsCoefficient vb (by intro impossible; cases impossible) p pair.symm
  · exact (ne rfl).elim

theorem StageBoundary.scratchAddress {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) :
    s.reg 2#5 - 64#64 = (stackRegion c.cpu).base := by
  rw [h.stack]
  change c.cpu.reg 2#5 - 688#64 - 64#64 = c.cpu.reg 2#5 - 752#64
  bv_omega

theorem StageBoundary.scratchDisjoint {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) :
    (⟨s.reg 2#5 - 64#64, 64⟩ : Region).Disjoint (fieldRegion (SlotAddress base s slot)) := by
  rw [h.scratchAddress]
  have geom : slice (stackRegion c.cpu) 0 64 = (⟨(stackRegion c.cpu).base, 64⟩ : Region) := by
    simp [slice]
  rw [← geom]
  cases slot with
  | «local» off =>
    rw [h.localAddress]
    have room : off + 32 ≤ 576 := valid.2
    exact disjointSlices (lo := 0) c.stack.ram.noWrap (by decide : 0 + 64 ≤ 752)
      (by omega : (64+off)+32 ≤ 752) (by decide) (by decide) (by omega)
  | output off =>
    change (slice (stackRegion c.cpu) 0 64).Disjoint
      (fieldRegion (s.reg 8#5 + BitVec.ofNat 64 off))
    rw [h.out]
    intro p both
    exact c.stackOutput p ⟨slice_inside (off := 0) c.stack.ram.noWrap (by decide : 0 + 64 ≤ 752)
      (by decide) p both.1, slice_inside c.outputRAM.noWrap valid.2 (by decide) p both.2⟩
  | coefficient =>
    intro p pair
    exact c.stackShared p (slice_inside (off := 0) c.stack.ram.noWrap (by decide : 0 + 64 ≤ 752)
      (by decide) p pair.1) (.inr (.inr (.inr (.inr pair.2))))

end Crypto.Ed25519.PointAdd.RISCV64
