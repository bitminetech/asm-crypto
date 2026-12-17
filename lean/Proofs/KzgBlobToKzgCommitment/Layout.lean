import Proofs.KzgBlobToKzgCommitment.Reference
import Proofs.HMACSHA256.RegionSlice
import Proofs.Borrow

set_option autoImplicit false
namespace Crypto.Kzg.BlobToKzgCommitment

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint regionSlice_valid
  regionSlice_subset disjoint_subsets stackRegion stackRegion_valid stackRegion_slice)

structure Buffers where
  settings : Address
  blob : Address
  work : Address
  count : Nat
  dest : Address

namespace Buffers

def setup (b : Buffers) : Region := ⟨b.settings,1198368⟩
def lagrange (b : Buffers) : Region := ⟨b.settings,589824⟩
def input (b : Buffers) : Region := ⟨b.blob,131072⟩
def scratch (b : Buffers) : Region := ⟨b.work,b.count⟩
def header (b : Buffers) : Region := ⟨b.work,8⟩
def output (b : Buffers) : Region := ⟨b.dest,48⟩
def poly (b : Buffers) := regionSlice b.scratch 8 131072
def point (b : Buffers) := regionSlice b.scratch 131080 144
def length (b : Buffers) := regionSlice b.scratch 131224 8
def arena (b : Buffers) := regionSlice b.scratch 131232 168232

def combination (b : Buffers) : G1Lincomb.Request :=
  ⟨b.settings,b.poly.base,b.length.base,b.arena.base,b.point.base,4096,168232⟩

structure Valid (b : Buffers) : Prop where
  setup : b.setup.Valid
  alignedSetup : b.settings.toNat % 8 = 0
  alignedOutput : b.dest.toNat % 8 = 0
  setupScratch : b.setup.Disjoint b.scratch
  setupOutput : b.setup.Disjoint b.output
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

theorem Ready.space (h : b.Ready) : 299464 ≤ b.scratch.bytes :=
  Nat.le_trans (by decide : 299464 ≤ required) h.capacity

theorem Ready.slice_aligned (h : b.Ready) (i : Nat) (off : i ≤ 299463) (align : i % 8 = 0) :
    (b.work + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  have valid : b.work.toNat + b.count ≤ 2^64 := h.scratch
  have enough : 299464 ≤ b.count := h.space
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : b.work.toNat + i < 2^64),Nat.add_mod,h.aligned,align]


theorem lagrange_eq (b : Buffers) : b.lagrange = regionSlice b.setup 0 589824 := by
  simp [lagrange,regionSlice,setup]

theorem Valid.lagrange_valid (h : b.Valid) : b.lagrange.Valid := by
  rw [lagrange_eq]
  exact regionSlice_valid _ _ _ h.setup (by change 0+589824 ≤ 1198368; decide)

theorem Valid.lagrange_inside (h : b.Valid) : ∀ p, b.lagrange.Contains p → b.setup.Contains p := by
  rw [lagrange_eq]
  exact regionSlice_inside _ _ _ h.setup (by change 0+589824 ≤ 1198368; decide)

theorem Ready.poly_valid (h : b.Ready) : b.poly.Valid :=
  regionSlice_valid _ 8 131072 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.poly_inside (h : b.Ready) :
    ∀ p, b.poly.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 8 131072 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.poly_aligned (h : b.Ready) : b.poly.base.toNat % 8 = 0 :=
  h.slice_aligned 8 (by decide) (by decide)

theorem Ready.point_valid (h : b.Ready) : b.point.Valid :=
  regionSlice_valid _ 131080 144 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.point_inside (h : b.Ready) :
    ∀ p, b.point.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 131080 144 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.point_aligned (h : b.Ready) : b.point.base.toNat % 8 = 0 :=
  h.slice_aligned 131080 (by decide) (by decide)

theorem Ready.length_valid (h : b.Ready) : b.length.Valid :=
  regionSlice_valid _ 131224 8 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.length_inside (h : b.Ready) :
    ∀ p, b.length.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 131224 8 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.length_aligned (h : b.Ready) : b.length.base.toNat % 8 = 0 :=
  h.slice_aligned 131224 (by decide) (by decide)

theorem Ready.arena_valid (h : b.Ready) : b.arena.Valid :=
  regionSlice_valid _ 131232 168232 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.arena_inside (h : b.Ready) :
    ∀ p, b.arena.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 131232 168232 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.arena_aligned (h : b.Ready) : b.arena.base.toNat % 8 = 0 :=
  h.slice_aligned 131232 (by decide) (by decide)

theorem Ready.header_poly (h : b.Ready) : b.header.Disjoint b.poly := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 8 131072 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.header_point (h : b.Ready) : b.header.Disjoint b.point := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 131080 144 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.header_length (h : b.Ready) : b.header.Disjoint b.length := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 131224 8 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.header_arena (h : b.Ready) : b.header.Disjoint b.arena := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 131232 168232 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_point (h : b.Ready) : b.poly.Disjoint b.point := by
  exact regionSlices_disjoint _ 8 131072 131080 144 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_length (h : b.Ready) : b.poly.Disjoint b.length := by
  exact regionSlices_disjoint _ 8 131072 131224 8 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_arena (h : b.Ready) : b.poly.Disjoint b.arena := by
  exact regionSlices_disjoint _ 8 131072 131232 168232 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.point_length (h : b.Ready) : b.point.Disjoint b.length := by
  exact regionSlices_disjoint _ 131080 144 131224 8 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.point_arena (h : b.Ready) : b.point.Disjoint b.arena := by
  exact regionSlices_disjoint _ 131080 144 131232 168232 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.length_arena (h : b.Ready) : b.length.Disjoint b.arena := by
  exact regionSlices_disjoint _ 131224 8 131232 168232 h.scratch (by decide) (Nat.le_trans (by decide) h.space)


theorem Ready.combination_valid (h : b.Ready) : b.combination.Valid := by
  refine ⟨by change 144*4096 < 2^64; decide, by change 8 ≤ 168232; decide,
    by change 168232 < 2^64; decide, h.lagrange_valid,h.poly_valid,h.length_valid,
    h.arena_valid,h.point_valid,fun p a => h.point_arena p ⟨a.2,a.1⟩,?_⟩
  rintro p (data | poly | len) (arena | point)
  · exact h.setupScratch p ⟨h.lagrange_inside p data,h.arena_inside p arena⟩
  · exact h.setupScratch p ⟨h.lagrange_inside p data,h.point_inside p point⟩
  · exact h.poly_arena p ⟨poly,arena⟩
  · exact h.poly_point p ⟨poly,point⟩
  · exact h.length_arena p ⟨len,arena⟩
  · exact h.point_length p ⟨point,len⟩

theorem Ready.combination_aligned (h : b.Ready) : b.combination.Aligned :=
  ⟨h.alignedSetup,h.poly_aligned,h.length_aligned,h.arena_aligned,h.point_aligned⟩

theorem Ready.combination_writes (h : b.Ready) (p : Address) (a : b.combination.writable p) :
    b.scratch.Contains p := a.elim (h.arena_inside p) (h.point_inside p)

theorem Ready.combination_live (h : b.Ready) (p : Address) (a : b.combination.live p) :
    b.setup.Contains p ∨ b.scratch.Contains p := by
  rcases a with (data|poly|len)|w
  · exact .inl (h.lagrange_inside p data)
  · exact .inr (h.poly_inside p poly)
  · exact .inr (h.length_inside p len)
  · exact .inr (h.combination_writes p w)

end Buffers
end Crypto.Kzg.BlobToKzgCommitment
