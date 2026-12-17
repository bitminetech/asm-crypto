import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMBeforeCall
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice frame_base_end regionSlice
  regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Kzg.ComputeChallenge (stack_child child_stack)

variable {s u : State} {b : Buffers} {q : Request} {fixed : Region → Prop}

/-- The child budget excludes all words still live in the caller. -/
structure ChildStack (s u : State) : Prop where
  level : u.sp = s.sp - 96#64
  room : 2736 ≤ (u.sp).toNat
  align : (u.sp).toNat % 16 = 0
  inside : ∀ d ≤ 2736, ∀ p, (stackRegion (u.sp) d).Contains p → (stack s).Contains p
  separate : ∀ d ≤ 2736, (stackRegion (u.sp) d).Disjoint (spill s)

theorem EntryData.child_stack (a : EntryData s b q fixed)
    (level : u.sp = s.sp - 96#64) : ChildStack s u := by
  have room := a.enough
  have aligned := a.aligned
  have top := frame_base_end (s.sp) 96 (by omega)
  have unpack (d : Nat) (fit : d ≤ 2736) :
      stackRegion (u.sp) d = regionSlice (stack s) (2832-(96+d)) d := by
    rw [level]
    exact Crypto.Kzg.ComputeChallenge.child_stack _ _ _ _ (by omega)
  constructor
  · exact level
  · rw [level]
    change (s.sp - 96#64).toNat + 96 = _ at top
    omega
  · rw [level]
    change (s.sp - 96#64).toNat + 96 = _ at top
    omega
  · intro d fit
    rw [unpack d fit]
    exact regionSlice_inside _ _ _ a.regions.stackValid (by change _ ≤ 2832;omega)
  · intro d fit
    rw [unpack d fit,spill_eq]
    exact regionSlices_disjoint _ _ _ _ _ a.regions.stackValid (by omega) (by change _ ≤ 2832;omega)

#print axioms EntryData.child_stack
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
