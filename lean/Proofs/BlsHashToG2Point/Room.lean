import Proofs.BlsHashToG2Point.Flow
import Proofs.BlsHashToG2Point.XmdSpace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 530000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned
  regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsG2Double (pointRegion)

variable {l : Layout} {b c : Block} {top : Address} {depth : Nat} {r : Region}

theorem Layout.Valid.area_outside (v : l.Valid) (sep : l.work.Disjoint r) (b : Block) :
    (l.area b).Disjoint r := fun p hit => sep p ⟨v.inside b p hit.1,hit.2⟩

theorem Layout.Valid.outside_area (v : l.Valid) (sep : r.Disjoint l.work) (b : Block) :
    r.Disjoint (l.area b) := fun p hit => sep p ⟨hit.1,v.inside b p hit.2⟩

theorem Layout.Valid.field_input (v : l.Valid) (i j : Fin 4) :
    (l.area (.limb i)).Disjoint (l.area (.chunk j)) := by
  intro p hit
  exact v.ordered (b := .chunk j) (c := .limb i) (by
    simp only [Block.offset,Block.bytes]; split_ifs <;> omega) p ⟨hit.2,hit.1⟩

theorem Layout.Valid.swu_input (v : l.Valid) (i j : Fin 2) :
    (l.area (.xy i)).Disjoint (l.area (.u j)) := by
  by_cases zero : j.val = 0
  · apply v.ordered
    simp only [Block.offset,Block.bytes,zero,if_true]
    omega
  · intro p hit
    exact v.ordered (b := .u j) (c := .xy i) (by
      simp only [Block.offset,Block.bytes,if_neg zero];omega) p ⟨hit.2,hit.1⟩

theorem Layout.Valid.iso_input (v : l.Valid) (i j : Fin 2) :
    (l.area (.q i)).Disjoint (l.area (.xy j)) := by
  intro p hit
  exact v.ordered (b := .xy j) (c := .q i) (by
    simp only [Block.offset,Block.bytes];omega) p ⟨hit.2,hit.1⟩

theorem Layout.Valid.sum_input (v : l.Valid) (i : Fin 2) :
    (l.area .sum).Disjoint (l.area (.q i)) :=
  v.ordered (by simp only [Block.offset,Block.bytes]; omega)

structure Room (l : Layout) (top : Address) (depth : Nat) : Prop where
  valid : l.Valid
  available : depth ≤ top.toNat
  work : (stackRegion top depth).Disjoint l.work
  point : (stackRegion top depth).Disjoint (pointRegion l.point)

namespace Room
variable (h : Room l top depth) {child link : Nat}
include h

theorem stack : (stackRegion top depth).Valid := stackRegion_valid _ _ h.available

theorem area (b : Block) : (stackRegion top depth).Disjoint (l.area b) :=
  h.valid.outside_area h.work b

theorem sub (size : child ≤ depth) {p : Address} (hit : (stackRegion top child).Contains p) :
    (stackRegion top depth).Contains p := by
  have eq : regionSlice (stackRegion top depth) (depth-child) child = stackRegion top child := by
    rw [stackRegion_slice _ _ _ _ (by omega),Nat.sub_sub_self size]
    rfl
  apply regionSlice_inside _ (depth-child) child h.stack (by change depth-child+child ≤ depth; omega)
  rw [eq]
  exact hit

theorem narrow (size : child ≤ depth) : Room l top child :=
  ⟨h.valid,Nat.le_trans size h.available,fun p hit => h.work p ⟨h.sub size hit.1,hit.2⟩,
    fun p hit => h.point p ⟨h.sub size hit.1,hit.2⟩⟩

theorem split (size : link+child ≤ depth) (aligned : top.toNat % 16 = 0) (multiple : link % 16 = 0) :
    XmdSpace l top link child :=
  ⟨h.valid,aligned,multiple,Nat.le_trans size h.available,(h.narrow size).work⟩

theorem split_stack (size : link+child ≤ depth) (p : Address)
    (hit : (stackRegion (savedAt top link) child).Contains p) : (stackRegion top depth).Contains p := by
  rw [← XmdSpace.lower] at hit
  apply h.sub size
  exact regionSlice_inside _ _ _ (h.narrow size).stack (by change 0+child ≤ link+child;omega) _ hit

theorem below (size : link+child ≤ depth) : Room l (savedAt top link) child := by
  have room := h.available
  have eq := HMACSHA256.frame_base_end top link (by omega)
  refine ⟨h.valid,?_,fun p hit => h.work p ⟨h.split_stack size p hit.1,hit.2⟩,
    fun p hit => h.point p ⟨h.split_stack size p hit.1,hit.2⟩⟩
  unfold savedAt
  omega

theorem frame {m n : Arm64.Memory} (b : Block)
    (same : ∀ p, ¬(stackRegion top depth).Contains p → ¬(l.area b).Contains p → n.cells p = m.cells p) :
    Keeps l m n b := fun p hit => same p (fun stk => h.work p ⟨stk,hit⟩)

end Room

#print axioms Layout.Valid.area_outside
#print axioms Layout.Valid.outside_area
#print axioms Layout.Valid.field_input
#print axioms Layout.Valid.swu_input
#print axioms Layout.Valid.iso_input
#print axioms Layout.Valid.sum_input
#print axioms Room.stack
#print axioms Room.area
#print axioms Room.sub
#print axioms Room.narrow
#print axioms Room.split
#print axioms Room.split_stack
#print axioms Room.below
#print axioms Room.frame

end Crypto.BlsHashToG2Point
