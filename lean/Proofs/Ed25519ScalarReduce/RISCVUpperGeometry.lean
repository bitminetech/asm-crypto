import Proofs.Ed25519ScalarReduce.RISCVUpperEntry

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.RISCV64 (CPU Addr)
open Crypto.P256.ModMul.RISCV64 (Footprints)

local notation "reordered" => ScalarMul.RISCV64.reordered

structure UpperFootprint (base : Addr) (cpu : CPU) : Prop where
  stack : Crypto.P256.ModMul.RISCV64.stackRegion (reordered (upperEntry cpu)) = regionSlice (stackRegion cpu) 0 32
  left : Crypto.P256.ModMul.RISCV64.leftRegion (reordered (upperEntry cpu)) = regionSlice (stackRegion cpu) 64 32
  right : Crypto.P256.ModMul.RISCV64.rightRegion (reordered (upperEntry cpu)) = regionSlice (poolRegion base) 104 32
  table : ScalarMul.RISCV64.modulusRegion (upperEntry cpu) = poolRegion base
  header : Crypto.P256.ModMul.RISCV64.constantRegion (reordered (upperEntry cpu)) = regionSlice (poolRegion base) 0 40
  result : Crypto.P256.ModMul.RISCV64.resultRegion (reordered (upperEntry cpu)) = regionSlice (stackRegion cpu) 128 32

attribute [local irreducible] beforeUpper upperEntry afterLower

theorem Invocation.upper_footprint {base : Addr} (call : Invocation base) : UpperFootprint base call.cpu := by
  let s := upperEntry call.cpu
  have args := call.upper_inputs
  have localsBase : (localRegion call.cpu).base = (stackRegion call.cpu).base + 32#64 := rfl
  have sp : (reordered s).reg 2 = (localRegion call.cpu).base := by
    rw [ScalarMul.RISCV64.reorder_effect]
    exact args.stack
  have left : (reordered s).reg 11 = (localRegion call.cpu).base + 32#64 := by
    rw [ScalarMul.RISCV64.reorder_effect]
    exact args.left
  have right : (reordered s).reg 12 = (poolRegion base).base + 104#64 := by
    rw [ScalarMul.RISCV64.reorder_effect]
    exact args.right
  have table : (reordered s).reg 13 = (poolRegion base).base := by
    rw [ScalarMul.RISCV64.reorder_effect]
    exact args.table
  have result : (reordered s).reg 10 = (localRegion call.cpu).base + 96#64 := by
    rw [ScalarMul.RISCV64.reorder_effect]
    exact args.result
  constructor
  · change (⟨(reordered s).reg 2 - 32#64, 32⟩ : Region) = regionSlice (stackRegion call.cpu) 0 32
    rw [sp, localsBase, BitVec.add_sub_cancel]
    simp only [regionSlice, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  · change (⟨(reordered s).reg 11, 32⟩ : Region) = regionSlice (stackRegion call.cpu) 64 32
    rw [left, localsBase]
    have atLeft : (stackRegion call.cpu).base + 32#64 + 32#64 = (stackRegion call.cpu).base + 64#64 := by bv_omega
    exact congrArg (fun p : Addr => (⟨p, 32⟩ : Region)) atLeft
  · exact congrArg (fun p : Addr => (⟨p, 32⟩ : Region)) right
  · exact congrArg (fun p : Addr => (⟨p, 136⟩ : Region)) table
  · change (⟨(reordered s).reg 13, 40⟩ : Region) = regionSlice (poolRegion base) 0 40
    rw [table]
    simp only [regionSlice, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  · change (⟨(reordered s).reg 10, 32⟩ : Region) = regionSlice (stackRegion call.cpu) 128 32
    rw [result, localsBase]
    have atResult : (stackRegion call.cpu).base + 32#64 + 96#64 = (stackRegion call.cpu).base + 128#64 := by bv_omega
    exact congrArg (fun p : Addr => (⟨p, 32⟩ : Region)) atResult

theorem Invocation.upper_regions {base : Addr} (call : Invocation base) : Footprints (reordered (upperEntry call.cpu)) := by
  have g := call.upper_footprint
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g.stack]
    exact regionSlice_valid _ 0 32 call.stack.valid (by change 32 ≤ 272; decide)
  · rw [g.result]
    exact regionSlice_valid _ 128 32 call.stack.valid (by change 160 ≤ 272; decide)
  · rw [g.left]
    exact regionSlice_valid _ 64 32 call.stack.valid (by change 96 ≤ 272; decide)
  · rw [g.right]
    exact regionSlice_valid _ 104 32 call.pool.valid (by change 136 ≤ 136; decide)
  · rw [g.header]
    exact regionSlice_valid _ 0 40 call.pool.valid (by change 40 ≤ 136; decide)
  · rw [g.stack, g.result]
    exact regionSlices_disjoint _ 0 32 128 32 call.stack.valid (by decide) (by change 160 ≤ 272; decide)
  · rw [g.stack, g.left]
    exact regionSlices_disjoint _ 0 32 64 32 call.stack.valid (by decide) (by change 96 ≤ 272; decide)
  · rw [g.stack, g.right]
    exact disjoint_subsets call.stackPool
      (regionSlice_inside _ 0 32 call.stack.valid (by change 32 ≤ 272; decide))
      (regionSlice_inside _ 104 32 call.pool.valid (by change 136 ≤ 136; decide))
  · rw [g.stack, g.header]
    exact disjoint_subsets call.stackPool
      (regionSlice_inside _ 0 32 call.stack.valid (by change 32 ≤ 272; decide))
      (regionSlice_inside _ 0 40 call.pool.valid (by change 40 ≤ 136; decide))

end Crypto.Ed25519.ScalarReduce.RISCV64
