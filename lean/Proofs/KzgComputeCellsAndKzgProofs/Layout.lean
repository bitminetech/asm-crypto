import Proofs.KzgComputeCellsAndKzgProofs.Reference
import Proofs.HMACSHA256.RegionSlice
import Proofs.Borrow

set_option autoImplicit false
namespace Crypto.Kzg.ComputeCellsAndKzgProofs

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint regionSlice_valid
  regionSlice_subset disjoint_subsets stackRegion stackRegion_valid stackRegion_slice)

structure Buffers where
  settings : Address
  blob : Address
  work : Address
  count : Nat
  cells : Address
  proofs : Address

namespace Buffers

def input (b : Buffers) : Region := ⟨b.blob,131072⟩
def scratch (b : Buffers) : Region := ⟨b.work,b.count⟩
def header (b : Buffers) : Region := ⟨b.work,8⟩
def output (b : Buffers) : Region := ⟨b.cells,262144⟩
def poly (b : Buffers) := regionSlice b.scratch 8 131072
def inverseRoots (b : Buffers) := regionSlice b.scratch 131080 131072
def setup (b : Buffers) : Region := ⟨b.settings,1198368⟩
def out (b : Buffers) : Region := ⟨b.proofs,6144⟩
def arena (b : Buffers) := regionSlice b.scratch 262152 720896
def fk (b : Buffers) : Fk20.Request := ⟨b.settings,b.poly.base,b.arena.base,b.cells,b.proofs⟩

structure Valid (b : Buffers) : Prop where
  setup : b.setup.Valid
  out : b.out.Valid
  setupAlignment : b.settings.toNat % 8 = 0
  proofAlignment : b.proofs.toNat % 8 = 0
  setupScratch : b.setup.Disjoint b.scratch
  setupOutput : b.setup.Disjoint b.output
  setupProof : b.setup.Disjoint b.out
  inputProof : b.input.Disjoint b.out
  outputProof : b.output.Disjoint b.out
  scratchProof : b.scratch.Disjoint b.out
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

theorem Ready.space (h : b.Ready) : 983048 ≤ b.scratch.bytes :=
  Nat.le_trans (by decide : 983048 ≤ required) h.capacity

theorem Ready.slice_aligned (h : b.Ready) (i : Nat) (off : i ≤ 983047) (align : i % 8 = 0) :
    (b.work + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  have valid : b.work.toNat + b.count ≤ 2^64 := h.scratch
  have enough : 983048 ≤ b.count := h.space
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

theorem Ready.arena_valid (h : b.Ready) : b.arena.Valid :=
  regionSlice_valid _ 262152 720896 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.arena_inside (h : b.Ready) :
    ∀ p, b.arena.Contains p → b.scratch.Contains p :=
  regionSlice_inside _ 262152 720896 h.scratch (Nat.le_trans (by decide) h.space)

theorem Ready.header_arena (h : b.Ready) : b.header.Disjoint b.arena := by
  rw [header_eq]
  exact regionSlices_disjoint _ 0 8 262152 720896 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.poly_arena (h : b.Ready) : b.poly.Disjoint b.arena :=
  regionSlices_disjoint _ 8 131072 262152 720896 h.scratch (by decide) (Nat.le_trans (by decide) h.space)

theorem Ready.child_aligned (h : b.Ready) (cells : b.cells.toNat % 8 = 0) : b.fk.Aligned :=
  ⟨h.setupAlignment,h.poly_aligned,h.slice_aligned 262152 (by decide) (by decide),cells,h.proofAlignment⟩

theorem Ready.child_valid (h : b.Ready) : b.fk.Valid := by
  refine ⟨h.setup,h.poly_valid,h.arena_valid,h.output,h.out,?_,?_,?_,h.outputProof⟩
  · rintro p (setup|poly) (arena|cells|out)
    · exact h.setupScratch p ⟨setup,h.arena_inside p arena⟩
    · exact h.setupOutput p ⟨setup,cells⟩
    · exact h.setupProof p ⟨setup,out⟩
    · exact h.poly_arena p ⟨poly,arena⟩
    · exact h.outputScratch p ⟨cells,h.poly_inside p poly⟩
    · exact h.scratchProof p ⟨h.poly_inside p poly,out⟩
  · exact fun p hit => h.outputScratch p ⟨hit.2,h.arena_inside p hit.1⟩
  · exact fun p hit => h.scratchProof p ⟨h.arena_inside p hit.1,hit.2⟩

#print axioms Ready.child_valid
end Buffers
end Crypto.Kzg.ComputeCellsAndKzgProofs
