import Proofs.KzgComputeCells.Reference
import Proofs.HMACSHA256.RegionSlice
import Proofs.Borrow

set_option autoImplicit false
namespace Crypto.Kzg.ComputeCells

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint regionSlice_valid
  regionSlice_subset disjoint_subsets stackRegion stackRegion_valid stackRegion_slice)

structure Buffers where
  blob : Address
  work : Address
  count : Nat
  cells : Address

namespace Buffers

def input (b : Buffers) : Region := ⟨b.blob,131072⟩
def scratch (b : Buffers) : Region := ⟨b.work,b.count⟩
def header (b : Buffers) : Region := ⟨b.work,8⟩
def output (b : Buffers) : Region := ⟨b.cells,262144⟩
def poly (b : Buffers) := regionSlice b.scratch 8 131072
def inverseRoots (b : Buffers) := regionSlice b.scratch 131080 131072
def values (b : Buffers) := regionSlice b.scratch 131080 262144
def forwardRoots (b : Buffers) := regionSlice b.scratch 393224 262144

structure Valid (b : Buffers) : Prop where
  input : b.input.Valid
  output : b.output.Valid
  scratch : b.scratch.Valid
  header : 8 ≤ b.count
  aligned : b.work.toNat % 8 = 0
  inputOutput : b.input.Disjoint b.output
  inputScratch : b.input.Disjoint b.scratch
  outputScratch : b.output.Disjoint b.scratch

variable {b : Buffers}

theorem header_eq (b : Buffers) : b.header = regionSlice b.scratch 0 8 := by
  simp [header,regionSlice,scratch]

theorem Valid.header_inside (h : b.Valid) :
    ∀ p, b.header.Contains p → b.scratch.Contains p := by
  rw [header_eq]
  exact regionSlice_inside _ _ _ h.scratch h.header

structure Ready (b : Buffers) : Prop extends b.Valid where
  capacity : required ≤ b.count

theorem Ready.space (h : b.Ready) : 655368 ≤ b.scratch.bytes :=
  Nat.le_trans (by decide : 655368 ≤ required) h.capacity

theorem Ready.slice_aligned (h : b.Ready) (i : Nat) (off : i ≤ 655367) (align : i % 8 = 0) :
    (b.work + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  have valid : b.work.toNat + b.count ≤ 2^64 := h.scratch
  have enough : 655368 ≤ b.count := h.space
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : b.work.toNat + i < 2^64),Nat.add_mod,h.aligned,align]

theorem Ready.inverse_inside_values (h : b.Ready) :
    ∀ p, b.inverseRoots.Contains p → b.values.Contains p :=
  regionSlice_subset _ _ _ _ _ h.scratch (by decide) (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_valid (h : b.Ready) : b.poly.Valid :=
  regionSlice_valid _ 8 131072 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.poly_inside (h : b.Ready) :
    ∀ p, b.poly.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 8 131072 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.poly_aligned (h : b.Ready) : b.poly.base.toNat % 8 = 0 :=
  h.slice_aligned 8 (by decide) (by decide)

theorem Ready.header_poly (h : b.Ready) : b.header.Disjoint b.poly := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 8 131072 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.inverseRoots_valid (h : b.Ready) : b.inverseRoots.Valid :=
  regionSlice_valid _ 131080 131072 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.inverseRoots_inside (h : b.Ready) :
    ∀ p, b.inverseRoots.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 131080 131072 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.inverseRoots_aligned (h : b.Ready) : b.inverseRoots.base.toNat % 8 = 0 :=
  h.slice_aligned 131080 (by decide) (by decide)

theorem Ready.header_inverseRoots (h : b.Ready) : b.header.Disjoint b.inverseRoots := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 131080 131072 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_inverseRoots (h : b.Ready) : b.poly.Disjoint b.inverseRoots := by
  exact regionSlices_disjoint _ 8 131072 131080 131072 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.values_valid (h : b.Ready) : b.values.Valid :=
  regionSlice_valid _ 131080 262144 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.values_inside (h : b.Ready) :
    ∀ p, b.values.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 131080 262144 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.values_aligned (h : b.Ready) : b.values.base.toNat % 8 = 0 :=
  h.slice_aligned 131080 (by decide) (by decide)

theorem Ready.header_values (h : b.Ready) : b.header.Disjoint b.values := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 131080 262144 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_values (h : b.Ready) : b.poly.Disjoint b.values := by
  exact regionSlices_disjoint _ 8 131072 131080 262144 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.forwardRoots_valid (h : b.Ready) : b.forwardRoots.Valid :=
  regionSlice_valid _ 393224 262144 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.forwardRoots_inside (h : b.Ready) :
    ∀ p, b.forwardRoots.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 393224 262144 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.forwardRoots_aligned (h : b.Ready) : b.forwardRoots.base.toNat % 8 = 0 :=
  h.slice_aligned 393224 (by decide) (by decide)

theorem Ready.header_forwardRoots (h : b.Ready) : b.header.Disjoint b.forwardRoots := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 393224 262144 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_forwardRoots (h : b.Ready) : b.poly.Disjoint b.forwardRoots := by
  exact regionSlices_disjoint _ 8 131072 393224 262144 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.inverseRoots_forwardRoots (h : b.Ready) : b.inverseRoots.Disjoint b.forwardRoots := by
  exact regionSlices_disjoint _ 131080 131072 393224 262144 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.values_forwardRoots (h : b.Ready) : b.values.Disjoint b.forwardRoots := by
  exact regionSlices_disjoint _ 131080 262144 393224 262144 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

end Buffers

/-- The nested stack omits the caller save area and any intermediate return slot. -/
theorem child_stack (sp : Address) (budget used depth : Nat)
    (fits : used + depth ≤ budget) :
    stackRegion (sp - BitVec.ofNat 64 used) depth =
      regionSlice (stackRegion sp budget) (budget - (used + depth)) depth := by
  rw [stackRegion_slice _ _ _ _ (by omega)]
  unfold stackRegion
  rw [BitVec.sub_sub,← BitVec.ofNat_add,show budget - (budget - (used + depth)) = used + depth by omega]

end Crypto.Kzg.ComputeCells
