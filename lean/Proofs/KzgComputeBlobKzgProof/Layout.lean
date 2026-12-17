import Proofs.KzgComputeBlobKzgProof.Reference
import Proofs.HMACSHA256.RegionSlice
import Proofs.Borrow

set_option autoImplicit false
namespace Crypto.Kzg.ComputeBlobKzgProof

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint regionSlice_valid
  regionSlice_subset disjoint_subsets stackRegion stackRegion_valid stackRegion_slice)

structure Buffers where
  settings : Address
  blob : Address
  z : Address
  work : Address
  count : Nat
  dest : Address

namespace Buffers

def setup (b : Buffers) : Region := ⟨b.settings,1198368⟩
def lagrange (b : Buffers) : Region := ⟨b.settings,589824⟩
def input (b : Buffers) : Region := ⟨b.blob,131072⟩
def encoded (b : Buffers) : Region := ⟨b.z,48⟩
def scratch (b : Buffers) : Region := ⟨b.work,b.count⟩
def header (b : Buffers) : Region := ⟨b.work,8⟩
def output (b : Buffers) : Region := ⟨b.dest,48⟩
def poly (b : Buffers) := regionSlice b.scratch 8 131072
def scalar (b : Buffers) := regionSlice b.scratch 131080 32
def value (b : Buffers) := regionSlice b.scratch 131112 32
def point (b : Buffers) := regionSlice b.scratch 131144 144
def arena (b : Buffers) := regionSlice b.scratch 131288 1310720

def transcript (b : Buffers) := regionSlice b.scratch 131288 131240

def opening (b : Buffers) : ProofImpl.Request :=
  ⟨b.settings,b.poly.base,b.scalar.base,b.arena.base,b.point.base,b.value.base⟩

structure Valid (b : Buffers) : Prop where
  setup : b.setup.Valid
  alignedSetup : b.settings.toNat % 8 = 0
  alignedOutput : b.dest.toNat % 8 = 0
  setupScratch : b.setup.Disjoint b.scratch
  setupOutput : b.setup.Disjoint b.output
  encoded : b.encoded.Valid
  encodedScratch : b.encoded.Disjoint b.scratch
  encodedOutput : b.encoded.Disjoint b.output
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

theorem Ready.space (h : b.Ready) : 1442008 ≤ b.scratch.bytes :=
  Nat.le_trans (by decide : 1442008 ≤ required) h.capacity

theorem Ready.slice_aligned (h : b.Ready) (i : Nat) (off : i ≤ 1442007) (align : i % 8 = 0) :
    (b.work + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  have valid : b.work.toNat + b.count ≤ 2^64 := h.scratch
  have enough : 1442008 ≤ b.count := h.space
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

theorem Ready.poly_inside (h : b.Ready) : ∀ p, b.poly.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 8 131072 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.poly_aligned (h : b.Ready) : b.poly.base.toNat % 8 = 0 :=
  h.slice_aligned 8 (by decide) (by decide)

theorem Ready.scalar_valid (h : b.Ready) : b.scalar.Valid :=
  regionSlice_valid _ 131080 32 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.scalar_inside (h : b.Ready) : ∀ p, b.scalar.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 131080 32 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.scalar_aligned (h : b.Ready) : b.scalar.base.toNat % 8 = 0 :=
  h.slice_aligned 131080 (by decide) (by decide)

theorem Ready.value_valid (h : b.Ready) : b.value.Valid :=
  regionSlice_valid _ 131112 32 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.value_inside (h : b.Ready) : ∀ p, b.value.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 131112 32 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.value_aligned (h : b.Ready) : b.value.base.toNat % 8 = 0 :=
  h.slice_aligned 131112 (by decide) (by decide)

theorem Ready.point_valid (h : b.Ready) : b.point.Valid :=
  regionSlice_valid _ 131144 144 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.point_inside (h : b.Ready) : ∀ p, b.point.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 131144 144 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.point_aligned (h : b.Ready) : b.point.base.toNat % 8 = 0 :=
  h.slice_aligned 131144 (by decide) (by decide)

theorem Ready.arena_valid (h : b.Ready) : b.arena.Valid :=
  regionSlice_valid _ 131288 1310720 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.arena_inside (h : b.Ready) : ∀ p, b.arena.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 131288 1310720 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.arena_aligned (h : b.Ready) : b.arena.base.toNat % 8 = 0 :=
  h.slice_aligned 131288 (by decide) (by decide)

theorem Ready.header_poly (h : b.Ready) : b.header.Disjoint b.poly := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 8 131072 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.header_scalar (h : b.Ready) : b.header.Disjoint b.scalar := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 131080 32 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.header_value (h : b.Ready) : b.header.Disjoint b.value := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 131112 32 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.header_point (h : b.Ready) : b.header.Disjoint b.point := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 131144 144 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.header_arena (h : b.Ready) : b.header.Disjoint b.arena := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 131288 1310720 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.header_transcript (h : b.Ready) : b.header.Disjoint b.transcript := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 131288 131240 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_scalar (h : b.Ready) : b.poly.Disjoint b.scalar := by
  exact regionSlices_disjoint _ 8 131072 131080 32 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_value (h : b.Ready) : b.poly.Disjoint b.value := by
  exact regionSlices_disjoint _ 8 131072 131112 32 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_point (h : b.Ready) : b.poly.Disjoint b.point := by
  exact regionSlices_disjoint _ 8 131072 131144 144 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_arena (h : b.Ready) : b.poly.Disjoint b.arena := by
  exact regionSlices_disjoint _ 8 131072 131288 1310720 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_transcript (h : b.Ready) : b.poly.Disjoint b.transcript := by
  exact regionSlices_disjoint _ 8 131072 131288 131240 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.scalar_value (h : b.Ready) : b.scalar.Disjoint b.value := by
  exact regionSlices_disjoint _ 131080 32 131112 32 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.scalar_point (h : b.Ready) : b.scalar.Disjoint b.point := by
  exact regionSlices_disjoint _ 131080 32 131144 144 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.scalar_arena (h : b.Ready) : b.scalar.Disjoint b.arena := by
  exact regionSlices_disjoint _ 131080 32 131288 1310720 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.scalar_transcript (h : b.Ready) : b.scalar.Disjoint b.transcript := by
  exact regionSlices_disjoint _ 131080 32 131288 131240 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.value_point (h : b.Ready) : b.value.Disjoint b.point := by
  exact regionSlices_disjoint _ 131112 32 131144 144 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.value_arena (h : b.Ready) : b.value.Disjoint b.arena := by
  exact regionSlices_disjoint _ 131112 32 131288 1310720 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.point_arena (h : b.Ready) : b.point.Disjoint b.arena := by
  exact regionSlices_disjoint _ 131144 144 131288 1310720 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.point_transcript (h : b.Ready) : b.point.Disjoint b.transcript := by
  exact regionSlices_disjoint _ 131144 144 131288 131240 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.transcript_valid (h : b.Ready) : b.transcript.Valid :=
  regionSlice_valid _ 131288 131240 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.transcript_inside (h : b.Ready) : ∀ p, b.transcript.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 131288 131240 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.transcript_aligned (h : b.Ready) : b.transcript.base.toNat % 8 = 0 :=
  h.slice_aligned 131288 (by decide) (by decide)

theorem Ready.opening_writes (h : b.Ready) (p : Address) (a : b.opening.writable p) :
    b.scratch.Contains p := a.elim (h.arena_inside p) (fun t => t.elim (h.point_inside p) (h.value_inside p))

theorem Ready.opening_live (h : b.Ready) (p : Address) (a : b.opening.live p) :
    b.setup.Contains p ∨ b.scratch.Contains p := by
  rcases a with (data|z|poly)|w
  · exact .inl data
  · exact .inr (h.scalar_inside p z)
  · exact .inr (h.poly_inside p poly)
  · exact .inr (h.opening_writes p w)

theorem Ready.opening_valid (h : b.Ready) : b.opening.Valid := by
  refine ⟨h.setup,h.poly_valid,h.scalar_valid,h.arena_valid,h.point_valid,h.value_valid,?_,
    fun p a => h.point_arena p ⟨a.2,a.1⟩, fun p a => h.value_arena p ⟨a.2,a.1⟩,
    fun p a => h.value_point p ⟨a.2,a.1⟩⟩
  rintro p (data|z|poly) w
  · exact h.setupScratch p ⟨data,h.opening_writes p w⟩
  · rcases w with a|a|a
    · exact h.scalar_arena p ⟨z,a⟩
    · exact h.scalar_point p ⟨z,a⟩
    · exact h.scalar_value p ⟨z,a⟩
  · rcases w with a|a|a
    · exact h.poly_arena p ⟨poly,a⟩
    · exact h.poly_point p ⟨poly,a⟩
    · exact h.poly_value p ⟨poly,a⟩

theorem Ready.opening_aligned (h : b.Ready) : b.opening.Aligned :=
  ⟨h.alignedSetup,h.poly_aligned,h.scalar_aligned,h.arena_aligned,h.point_aligned,h.value_aligned⟩

end Buffers
end Crypto.Kzg.ComputeBlobKzgProof
