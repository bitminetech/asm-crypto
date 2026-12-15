import Proofs.BlsFinalExponentiation.ARMResources

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (whole isCanonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Arm64 (State)

variable {base : Word} {l : Layout} {st : Stage} {s : State}

structure Readable (m : Arm64.Memory) (p : Word) (area : Region) : Prop where
  valid : (whole p).Valid
  aligned : p.toNat % 8 = 0
  apart : (whole p).Disjoint area
  read : ∀ a, (whole p).Contains a → m.canRead a 1 = true

structure Writable (base : Word) (m : Arm64.Memory) (r : Region) : Prop where
  write : ∀ p, r.Contains p → m.canWrite p 1 = true
  constants : ∀ p, r.Contains p → ¬Constant base p
  code : ∀ p, r.Contains p → ∀ i, ¬(imageRegion base i).Contains p

theorem Writable.image {m : Arm64.Memory} {r : Region} (h : Writable base m r) (i : Image) :
    r.Disjoint (imageRegion base i) :=
  fun p both => h.code p both.1 i both.2

theorem Writable.away {m : Arm64.Memory} {r other : Region} (h : Writable base m r)
    (inside : ∀ p, other.Contains p → Constant base p) :
    r.Disjoint other :=
  fun p both => h.constants p both.1 (inside p both.2)

theorem Launch.frame {n : Nat} (h : Launch base l st s) (bound : n ≤ 3664) :
    Writable base s.mem (stackRegion s.sp n) := by
  have access := fun p hit => h.storage.write p (.inl (h.inside n bound p hit))
  exact ⟨fun p a => (access p a).1,fun p a => (access p a).2.1,fun p a => (access p a).2.2⟩

theorem Launch.readFrame {n : Nat} (h : Launch base l st s) (bound : n ≤ 3664) :
    ∀ p, (stackRegion s.sp n).Contains p → s.mem.canRead p 1 = true :=
  fun p a => h.storage.area p (h.inside n bound p a)

theorem Launch.slot {n : Nat} (h : Launch base l st s) (bound : n ≤ 3664) (i : Slot) :
    Readable s.mem (i.address l) (stackRegion s.sp n) :=
  ⟨i.valid h.storage.valid,h.storage.aligned i,
    fun p both => Slot.child_disjoint h.storage.valid i p ⟨h.inside n bound p both.2,both.1⟩,
    h.storage.inputs i⟩

theorem Launch.output (h : Launch base l st s) :
    Writable base s.mem (st.site.dst.region l) := by
  have access := fun p hit => h.storage.write p (.inr ⟨st.site.dst,h.inputs.mutable,hit⟩)
  exact ⟨fun p a => (access p a).1,fun p a => (access p a).2.1,fun p a => (access p a).2.2⟩

theorem Launch.arg0 (h : Launch base l st s) :
    s.readReg64 .x0 = st.site.src.address l := h.first

theorem Launch.arg2 (h : Launch base l st s) (last : st.site.arg2 = some (.data st.site.dst)) :
    s.readReg64 .x2 = st.site.dst.address l := h.last _ last

theorem Launch.readable {n : Nat} (h : Launch base l st s) (bound : n ≤ 3664)
    {i : Slot} {p : Word} (loc : p = i.address l) : Readable s.mem p (stackRegion s.sp n) :=
  loc.symm ▸ h.slot bound i

theorem Launch.canonical (h : Launch base l st s) : isCanonical s.mem (s.readReg64 .x0) := by
  rw [h.arg0]
  exact h.inputs.canonical

theorem Launch.separate (h : Launch base l st s) {p : Word} (loc : p = st.site.dst.address l) :
    (whole p).Disjoint (whole (s.readReg64 .x0)) := by
  rw [h.arg0, loc]
  exact Slot.apart h.storage.valid h.inputs.separate

theorem Launch.writable (h : Launch base l st s) {p : Word} (loc : p = st.site.dst.address l) :
    Writable base s.mem (whole p) := by
  rw [loc]
  exact h.output

theorem disjoint_rev {r t : Region} (h : r.Disjoint t) : t.Disjoint r :=
  fun p both => h p ⟨both.2,both.1⟩

theorem four_of_eight (p : Word) (h : p.toNat % 8 = 0) : p.toNat % 4 = 0 := by omega

end Crypto.BlsFinalExponentiation.ARM64
