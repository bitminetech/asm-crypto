import Proofs.KzgComputeChallenge.Reference
import Proofs.HMACSHA256.RegionSlice
import Proofs.Borrow

set_option autoImplicit false
namespace Crypto.Kzg.ComputeChallenge

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint regionSlice_valid
  regionSlice_subset disjoint_subsets stackRegion stackRegion_valid stackRegion_slice)

structure Buffers where
  blob : Address
  commitment : Address
  work : Address
  count : Nat
  outputPointer : Address

namespace Buffers

def input (b : Buffers) : Region := ⟨b.blob,131072⟩
def commit (b : Buffers) : Region := ⟨b.commitment,48⟩
def scratch (b : Buffers) : Region := ⟨b.work,b.count⟩
def header (b : Buffers) : Region := ⟨b.work,8⟩
def output (b : Buffers) : Region := ⟨b.outputPointer,32⟩
def poly (b : Buffers) := regionSlice b.scratch 8 131072
def point (b : Buffers) := regionSlice b.scratch 131080 144
def digest (b : Buffers) := regionSlice b.scratch 131224 32
def transcript (b : Buffers) := regionSlice b.scratch 131256 131240

structure Valid (b : Buffers) : Prop where
  input : b.input.Valid
  commitmentValid : b.commit.Valid
  commitOutput : b.commit.Disjoint b.output
  commitScratch : b.commit.Disjoint b.scratch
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

theorem Ready.space (h : b.Ready) : 262496 ≤ b.scratch.bytes :=
  Nat.le_trans (by decide : 262496 ≤ required) h.capacity

theorem Ready.slice_aligned (h : b.Ready) (i : Nat) (off : i ≤ 262495) (align : i % 8 = 0) :
    (b.work + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  have valid : b.work.toNat + b.count ≤ 2^64 := h.scratch
  have enough : 262496 ≤ b.count := h.space
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : b.work.toNat + i < 2^64),Nat.add_mod,h.aligned,align]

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

theorem Ready.point_valid (h : b.Ready) : b.point.Valid :=
  regionSlice_valid _ 131080 144 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.point_inside (h : b.Ready) :
    ∀ p, b.point.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 131080 144 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.point_aligned (h : b.Ready) : b.point.base.toNat % 8 = 0 :=
  h.slice_aligned 131080 (by decide) (by decide)

theorem Ready.header_point (h : b.Ready) : b.header.Disjoint b.point := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 131080 144 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_point (h : b.Ready) : b.poly.Disjoint b.point :=
  regionSlices_disjoint _ 8 131072 131080 144 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.digest_valid (h : b.Ready) : b.digest.Valid :=
  regionSlice_valid _ 131224 32 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.digest_inside (h : b.Ready) :
    ∀ p, b.digest.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 131224 32 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.digest_aligned (h : b.Ready) : b.digest.base.toNat % 8 = 0 :=
  h.slice_aligned 131224 (by decide) (by decide)

theorem Ready.header_digest (h : b.Ready) : b.header.Disjoint b.digest := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 131224 32 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_digest (h : b.Ready) : b.poly.Disjoint b.digest :=
  regionSlices_disjoint _ 8 131072 131224 32 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.point_digest (h : b.Ready) : b.point.Disjoint b.digest :=
  regionSlices_disjoint _ 131080 144 131224 32 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.transcript_valid (h : b.Ready) : b.transcript.Valid :=
  regionSlice_valid _ 131256 131240 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.transcript_inside (h : b.Ready) :
    ∀ p, b.transcript.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 131256 131240 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.transcript_aligned (h : b.Ready) : b.transcript.base.toNat % 8 = 0 :=
  h.slice_aligned 131256 (by decide) (by decide)

theorem Ready.header_transcript (h : b.Ready) : b.header.Disjoint b.transcript := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 131256 131240 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_transcript (h : b.Ready) : b.poly.Disjoint b.transcript :=
  regionSlices_disjoint _ 8 131072 131256 131240 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.point_transcript (h : b.Ready) : b.point.Disjoint b.transcript :=
  regionSlices_disjoint _ 131080 144 131256 131240 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.digest_transcript (h : b.Ready) : b.digest.Disjoint b.transcript :=
  regionSlices_disjoint _ 131224 32 131256 131240 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

end Buffers

/-- The nested stack omits the caller save area and any intermediate return slot. -/
theorem child_stack (sp : Address) (budget used depth : Nat)
    (fits : used + depth ≤ budget) :
    stackRegion (sp - BitVec.ofNat 64 used) depth =
      regionSlice (stackRegion sp budget) (budget - (used + depth)) depth := by
  rw [stackRegion_slice _ _ _ _ (by omega)]
  unfold stackRegion
  rw [BitVec.sub_sub,← BitVec.ofNat_add,show budget - (budget - (used + depth)) = used + depth by omega]

end Crypto.Kzg.ComputeChallenge
