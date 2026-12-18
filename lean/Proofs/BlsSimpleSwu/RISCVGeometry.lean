import Proofs.BlsSimpleSwu.RISCVInvocation

set_option autoImplicit false
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_slice regionSlice_subset)

def workArea (s : CPU) := regionSlice (frame s) 1552 880

def childArea (s : CPU) (bytes : Nat) : Region := regionSlice (frame s) (1552 - bytes) bytes

def scratch (s : CPU) (off len : Nat) : Region := regionSlice (frame s) (1552 + off) len

theorem work_base (s : CPU) : (workArea s).base = workingStack s := by
  rw [workArea, frame, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem scratch_base (s : CPU) (off len : Nat) :
    (scratch s off len).base = workingStack s + BitVec.ofNat 64 off := by
  change (frame s).base + BitVec.ofNat 64 (1552 + off) = _
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact congrArg (· + BitVec.ofNat 64 off) (work_base s)

theorem child_base (s : CPU) (n : Nat) (bound : n ≤ 1552) :
    (childArea s n).base = workingStack s - BitVec.ofNat 64 n := by
  change (frame s).base + BitVec.ofNat 64 (1552 - n) = _
  rw [← work_base]
  change _ = (frame s).base + BitVec.ofNat 64 1552 - _
  have split := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel bound)
  rw [BitVec.ofNat_add] at split
  rw [← split, ← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem local_valid {base : Addr} (c : Resources base) (offset bytes : Nat)
    (fits : offset + bytes ≤ 2544) : (regionSlice (frame c.cpu) offset bytes).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) fits

theorem local_inside {base : Addr} (c : Resources base) (offset bytes : Nat)
    (fits : offset + bytes ≤ 2544) {p : Addr}
    (member : (regionSlice (frame c.cpu) offset bytes).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) fits p member

theorem local_disjoint {base : Addr} (c : Resources base) (a aLen b bLen : Nat)
    (ordered : a + aLen ≤ b) (fits : b + bLen ≤ 2544) :
    (regionSlice (frame c.cpu) a aLen).Disjoint (regionSlice (frame c.cpu) b bLen) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) ordered fits

variable {base : Addr}

theorem work_region (s : CPU) :
    (layout s).workArea = workArea s := by
  change Region.mk (workingStack s) 880 = _
  rw [← work_base]
  rfl

theorem layout_valid (c : Resources base) : (layout c.cpu).Valid := by
  have inside {p : Addr} (h : (layout c.cpu).workArea.Contains p) : (frame c.cpu).Contains p := by
    rw [work_region] at h
    exact local_inside c 1552 880 (by decide) h
  refine ⟨c.inputWindow.extent, (c.literals .table).extent, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [work_region]
    exact local_valid c 1552 880 (by decide)
  · exact fun p h => c.separated p (.inr (inside h.1)) (.inl h.2)
  · exact fun p h => c.separated p (.inr (inside h.1)) (.inr (.inr ⟨.table,h.2⟩))
  · exact fun p h => c.separated p (.inr (local_inside c 0 1552 (by decide) h.1)) (.inl h.2)
  · exact fun p h => c.separated p (.inr (local_inside c 0 1552 (by decide) h.1))
      (.inr (.inr ⟨.table,h.2⟩))
  · rw [work_region]
    exact local_disjoint c 0 1552 1552 880 (by decide) (by decide)

#print axioms work_base
#print axioms scratch_base
#print axioms child_base
#print axioms local_valid
#print axioms local_inside
#print axioms local_disjoint
#print axioms work_region
#print axioms layout_valid

end Crypto.BlsSimpleSwu.RISCV64
