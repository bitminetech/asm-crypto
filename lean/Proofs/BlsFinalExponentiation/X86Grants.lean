import Proofs.BlsFinalExponentiation.X86Resources

namespace Crypto.BlsFinalExponentiation.X86_64

open Crypto.Baseline (Region)
open X86 Crypto.Baseline
open Crypto.BlsFp6Mul.X86_64 (Read Write)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Mul (whole isCanonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)

variable [FeatureProfile] {start : Cpu} {a : Authority} {l : Layout} {st : Stage} {s : Cpu}

structure Readable (a : Authority) (p : Val) (area : Region) : Prop where
  valid : (whole p).Valid
  aligned : p.toNat % 8 = 0
  apart : (whole p).Disjoint area
  read : Read (whole p) a

structure Writable (start : Cpu) (a : Authority) (r : Region) : Prop where
  write : Write r a
  constants : ∀ p, r.Contains p → ¬Constant start p
  code : ∀ p, r.Contains p → ∀ i, ¬(text start i).Contains p

theorem Writable.image {r : Region} (h : Writable start a r) (i : Image) :
    r.Disjoint (text start i) :=
  fun p both => h.code p both.1 i both.2

theorem Writable.away {r other : Region} (h : Writable start a r)
    (inside : ∀ p, other.Contains p → Constant start p) :
    r.Disjoint other :=
  fun p both => h.constants p both.1 (inside p both.2)

theorem Launch.frame {n : Nat} (h : Launch start a l st s) (bound : n ≤ 3560) :
    Writable start a (stackRegion (s.regs.get .rsp) n) := by
  have access := fun p hit => h.storage.write p (.inl (h.inside n bound p hit))
  exact ⟨fun p a => (access p a).1,fun p a => (access p a).2.1,fun p a => (access p a).2.2⟩

theorem Launch.readFrame {n : Nat} (h : Launch start a l st s) (bound : n ≤ 3560) :
    ∀ p, (stackRegion (s.regs.get .rsp) n).Contains p → canonical p = true ∧ a.readable p :=
  fun p a => h.storage.area p (h.inside n bound p a)

theorem Launch.slot {n : Nat} (h : Launch start a l st s) (bound : n ≤ 3560) (i : Slot) :
    Readable a (i.address l) (stackRegion (s.regs.get .rsp) n) :=
  ⟨i.valid h.storage.valid,h.storage.aligned i,
    fun p both => Slot.child_disjoint h.storage.valid i p ⟨h.inside n bound p both.2,both.1⟩,
    h.storage.inputs i⟩

theorem Launch.output (h : Launch start a l st s) :
    Writable start a (st.site.dst.region l) := by
  have access := fun p hit => h.storage.write p (.inr ⟨st.site.dst,h.inputs.mutable,hit⟩)
  exact ⟨fun p a => (access p a).1,fun p a => (access p a).2.1,fun p a => (access p a).2.2⟩

theorem Launch.arg0 (h : Launch start a l st s) :
    s.regs.get .rdi = st.site.src.address l := h.first

theorem Launch.arg2 (h : Launch start a l st s) (last : st.site.arg2 = some (.data st.site.dst)) :
    s.regs.get .rdx = st.site.dst.address l := h.last _ last

theorem Launch.readable {n : Nat} (h : Launch start a l st s) (bound : n ≤ 3560)
    {i : Slot} {p : Val} (loc : p = i.address l) : Readable a p (stackRegion (s.regs.get .rsp) n) :=
  loc.symm ▸ h.slot bound i

theorem Launch.canonical (h : Launch start a l st s) : isCanonical (byteView s.mem) (s.regs.get .rdi) := by
  rw [h.arg0]
  exact h.inputs.canonical

theorem Launch.separate (h : Launch start a l st s) {p : Val} (loc : p = st.site.dst.address l) :
    (whole p).Disjoint (whole (s.regs.get .rdi)) := by
  rw [h.arg0, loc]
  exact Slot.apart h.storage.valid h.inputs.separate

theorem Launch.writable (h : Launch start a l st s) {p : Val} (loc : p = st.site.dst.address l) :
    Writable start a (whole p) := by
  rw [loc]
  exact h.output

theorem disjoint_rev {r t : Region} (h : r.Disjoint t) : t.Disjoint r :=
  fun p both => h p ⟨both.2,both.1⟩

def returnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩

theorem Launch.slotEq (h : Launch start a l st s) : regionSlice l.child 3560 8 = returnSlot s := by
  rw [h.depth]
  simp [regionSlice, returnSlot, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem Launch.fitsLink (h : Launch start a l st s) : 3560 + 8 ≤ l.child.bytes := by
  rw [h.depth]

theorem Launch.validLink (h : Launch start a l st s) : (returnSlot s).Valid :=
  h.slotEq ▸ regionSlice_valid _ 3560 8 h.valid h.fitsLink

theorem Launch.linkInside (h : Launch start a l st s) (p : Val) (hit : (returnSlot s).Contains p) :
    l.child.Contains p :=
  regionSlice_inside _ 3560 8 h.valid h.fitsLink p (by rw [h.slotEq]; exact hit)

theorem Launch.readLink (h : Launch start a l st s) : Read (returnSlot s) a :=
  fun p hit => h.storage.area p (h.linkInside p hit)

theorem Launch.outputLink (h : Launch start a l st s) {p : Val} (loc : p = st.site.dst.address l) :
    (whole p).Disjoint (returnSlot s) := by
  rw [loc]
  exact fun q hit => Slot.child_disjoint h.storage.valid st.site.dst q ⟨h.linkInside q hit.2,hit.1⟩

theorem Launch.stackLink {n : Nat} (h : Launch start a l st s) (bound : n ≤ 3560) :
    (stackRegion (s.regs.get .rsp) n).Disjoint (returnSlot s) := by
  have dis := regionSlices_disjoint _ 0 3560 3560 8 h.valid (by decide) h.fitsLink
  rw [h.slotEq, h.depth] at dis
  have eq : regionSlice ⟨s.regs.get .rsp - 3560#64, 3568⟩ 0 3560 = stackRegion (s.regs.get .rsp) 3560 := by
    simp [regionSlice,stackRegion]
  rw [eq] at dis
  intro p both
  refine dis p ⟨?_,both.2⟩
  apply regionSlice_inside _ (3560-n) n (stackRegion_valid _ _ h.available)
  · change 3560-n+n ≤ 3560; omega
  · rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by omega), Nat.sub_sub_self bound]
    exact both.1

end Crypto.BlsFinalExponentiation.X86_64
