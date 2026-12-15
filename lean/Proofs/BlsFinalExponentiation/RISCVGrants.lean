import Proofs.BlsFinalExponentiation.RISCVResources

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFp12Frobenius.RISCV64 (Read Write)
open Crypto.BlsFp12Mul (whole isCanonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice)

variable {start : CPU} {a : BorrowScope} {l : Layout} {st : Stage} {s : CPU}

structure Readable (s : CPU) (p : Addr) (area : Region) : Prop where
  window : Window (whole p)
  apart : (whole p).Disjoint area
  read : Read (whole p) s.mem

structure Output (start s : CPU) (r : Region) : Prop where
  write : Write r s.mem
  constants : ∀ p, r.Contains p → ¬Constant start p
  code : ∀ p, r.Contains p → ¬Text start p

theorem Output.image {r : Region} (h : Output start s r) {b cs} (image : Linked start b cs) :
    r.Disjoint ⟨b,Crypto.Keccak256.byteLength cs + 2⟩ :=
  fun p both => h.code p both.1 ⟨_,_,image,both.2⟩

theorem Launch.ram {n : Nat} (h : Launch start a l st s) (bound : n ≤ 3728) (pos : 0 < n) :
    RAMWindow (stackRegion (s.reg 2#5) n).base n := by
  have r := h.storage.stack.offset (k := 3728-n) (size := n) (by omega) pos
  rw [h.depth] at r
  have eq := stackRegion_slice (s.reg 2#5) 3728 (3728-n) n (by omega)
  rw [Nat.sub_sub_self bound] at eq
  unfold stackRegion
  rw [←eq]
  exact r

theorem Resources.protect (h : Resources start a l s) (p : Addr) (read : s.mem.canRead p 1 = true) :
    a.protected p := by
  apply h.permissions.read
  simp [Arm64.Memory.canRead, Arm64.Memory.allPerm] at read
  exact read.1

theorem Output.away {r other : Region} (h : Output start s r)
    (inside : ∀ p, other.Contains p → Constant start p) :
    r.Disjoint other :=
  fun p both => h.constants p both.1 (inside p both.2)

theorem Launch.frame {n : Nat} (h : Launch start a l st s) (bound : n ≤ 3728) :
    Output start s (stackRegion (s.reg 2#5) n) := by
  have access := fun p hit => h.storage.write p (.inl (h.inside n bound p hit))
  exact ⟨fun p a => (access p a).1,fun p a => (access p a).2.1,fun p a => (access p a).2.2⟩

theorem Launch.readFrame {n : Nat} (h : Launch start a l st s) (bound : n ≤ 3728) :
    ∀ p, (stackRegion (s.reg 2#5) n).Contains p → s.mem.canRead p 1 = true :=
  fun p a => h.storage.area p (h.inside n bound p a)

theorem Launch.slot {n : Nat} (h : Launch start a l st s) (bound : n ≤ 3728) (i : Slot) :
    Readable s (i.address l) (stackRegion (s.reg 2#5) n) :=
  ⟨h.storage.slots i,
    fun p both => Slot.child_disjoint h.storage.valid i p ⟨h.inside n bound p both.2,both.1⟩,
    h.storage.inputs i⟩

theorem Launch.output (h : Launch start a l st s) :
    Output start s (st.site.dst.region l) := by
  have access := fun p hit => h.storage.write p (.inr ⟨st.site.dst,h.inputs.mutable,hit⟩)
  exact ⟨fun p a => (access p a).1,fun p a => (access p a).2.1,fun p a => (access p a).2.2⟩

theorem Launch.arg0 (h : Launch start a l st s) :
    s.reg 10#5 = st.site.src.address l := h.first

theorem Launch.arg2 (h : Launch start a l st s) (last : st.site.arg2 = some (.data st.site.dst)) :
    s.reg 12#5 = st.site.dst.address l := h.last _ last

theorem Launch.readable {n : Nat} (h : Launch start a l st s) (bound : n ≤ 3728)
    {i : Slot} {p : Addr} (loc : p = i.address l) : Readable s p (stackRegion (s.reg 2#5) n) :=
  loc.symm ▸ h.slot bound i

theorem Launch.canonical (h : Launch start a l st s) : isCanonical s.mem (s.reg 10#5) := by
  rw [h.arg0]
  exact h.inputs.canonical

theorem Launch.separate (h : Launch start a l st s) {p : Addr} (loc : p = st.site.dst.address l) :
    (whole p).Disjoint (whole (s.reg 10#5)) := by
  rw [h.arg0, loc]
  exact Slot.apart h.storage.valid h.inputs.separate

theorem Launch.writable (h : Launch start a l st s) {p : Addr} (loc : p = st.site.dst.address l) :
    Output start s (whole p) := by
  rw [loc]
  exact h.output

theorem disjoint_rev {r t : Region} (h : r.Disjoint t) : t.Disjoint r :=
  fun p both => h p ⟨both.2,both.1⟩

end Crypto.BlsFinalExponentiation.RISCV64
