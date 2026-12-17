import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVBeforeCall
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice frame_base_end regionSlice
  regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Kzg.ComputeChallenge (stack_child child_stack)

variable {s u : CPU} {b : Buffers} {q : Request} {fixed : Region → Prop}

/-- The child budget excludes all words still live in the caller. -/
structure ChildStack (s u : CPU) : Prop where
  level : u.reg 2#5 = s.reg 2#5 - 112#64
  room : 2880 ≤ (u.reg 2#5).toNat
  align : (u.reg 2#5).toNat % 16 = 0
  inside : ∀ d ≤ 2880, ∀ p, (stackRegion (u.reg 2#5) d).Contains p → (stack s).Contains p
  separate : ∀ d ≤ 2880, (stackRegion (u.reg 2#5) d).Disjoint (spill s)

theorem EntryData.child_stack (a : EntryData s b q fixed)
    (level : u.reg 2#5 = s.reg 2#5 - 112#64) : ChildStack s u := by
  have room := a.enough
  have aligned := a.aligned
  have top := frame_base_end (s.reg 2#5) 112 (by omega)
  have unpack (d : Nat) (fit : d ≤ 2880) :
      stackRegion (u.reg 2#5) d = regionSlice (stack s) (2992-(112+d)) d := by
    rw [level]
    exact Crypto.Kzg.ComputeChallenge.child_stack _ _ _ _ (by omega)
  constructor
  · exact level
  · rw [level]
    change (s.reg 2#5 - 112#64).toNat + 112 = _ at top
    omega
  · rw [level]
    change (s.reg 2#5 - 112#64).toNat + 112 = _ at top
    omega
  · intro d fit
    rw [unpack d fit]
    exact regionSlice_inside _ _ _ a.regions.stackValid (by change _ ≤ 2992;omega)
  · intro d fit
    rw [unpack d fit,spill_eq]
    exact regionSlices_disjoint _ _ _ _ _ a.regions.stackValid (by omega) (by change _ ≤ 2992;omega)

#print axioms EntryData.child_stack
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
