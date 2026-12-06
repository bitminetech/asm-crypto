import Proofs.Ed25519ScalarReduce.RISCVLowerEntry

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.RISCV64 (CPU Addr)

local notation "reordered" => ScalarMul.RISCV64.reordered
local notation "Product" => Crypto.P256.ModMul.RISCV64.Footprints

structure LowerFootprint (base : Addr) (cpu : CPU) : Prop where
  stack : Crypto.P256.ModMul.RISCV64.stackRegion (reordered (lowerEntry cpu)) = regionSlice (stackRegion cpu) 0 32
  left : Crypto.P256.ModMul.RISCV64.leftRegion (reordered (lowerEntry cpu)) = regionSlice (stackRegion cpu) 32 32
  right : Crypto.P256.ModMul.RISCV64.rightRegion (reordered (lowerEntry cpu)) = regionSlice (poolRegion base) 72 32
  table : ScalarMul.RISCV64.modulusRegion (lowerEntry cpu) = poolRegion base
  header : Crypto.P256.ModMul.RISCV64.constantRegion (reordered (lowerEntry cpu)) = regionSlice (poolRegion base) 0 40
  result : Crypto.P256.ModMul.RISCV64.resultRegion (reordered (lowerEntry cpu)) = regionSlice (stackRegion cpu) 96 32

attribute [local irreducible] lowerEntry beforeLower copied

theorem Invocation.lower_footprint {base : Addr} (call : Invocation base) : LowerFootprint base call.cpu := by
  let s := lowerEntry call.cpu
  have args := call.lower_inputs
  have localsBase : (localRegion call.cpu).base = (stackRegion call.cpu).base + 32#64 := rfl
  have childSP : (reordered s).reg 2 = s.reg 2 := by
    rw [ScalarMul.RISCV64.reorder_effect]
    rfl
  have childLeft : (reordered s).reg 11 = s.reg 10 := by
    rw [ScalarMul.RISCV64.reorder_effect]
    rfl
  have childRight : (reordered s).reg 12 = s.reg 11 := by
    rw [ScalarMul.RISCV64.reorder_effect]
    rfl
  have childTable : (reordered s).reg 13 = s.reg 12 := by
    rw [ScalarMul.RISCV64.reorder_effect]
    rfl
  have childResult : (reordered s).reg 10 = s.reg 13 := by
    rw [ScalarMul.RISCV64.reorder_effect]
    rfl
  have sp : s.reg 2 = (localRegion call.cpu).base := args.stack
  have src : s.reg 10 = (localRegion call.cpu).base := args.left
  have rhs : s.reg 11 = (poolRegion base).base + 72#64 := args.right
  have table : s.reg 12 = (poolRegion base).base := args.table
  have out : s.reg 13 = (localRegion call.cpu).base + 64#64 := args.result
  constructor
  · change (⟨(reordered s).reg 2 - 32#64, 32⟩ : Region) = regionSlice (stackRegion call.cpu) 0 32
    rw [childSP, sp, localsBase, BitVec.add_sub_cancel]
    simp only [regionSlice, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  · exact congrArg (fun p : Addr => (⟨p, 32⟩ : Region)) (childLeft.trans (src.trans localsBase))
  · exact congrArg (fun p : Addr => (⟨p, 32⟩ : Region)) (childRight.trans rhs)
  · exact congrArg (fun p : Addr => (⟨p, 136⟩ : Region)) (childTable.trans table)
  · change (⟨(reordered s).reg 13, 40⟩ : Region) = regionSlice (poolRegion base) 0 40
    rw [childTable, table]
    simp only [regionSlice, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  · change (⟨(reordered s).reg 10, 32⟩ : Region) = regionSlice (stackRegion call.cpu) 96 32
    rw [childResult, out, localsBase]
    congr 1
    bv_omega

theorem Invocation.lower_regions {base : Addr} (call : Invocation base) : Product (reordered (lowerEntry call.cpu)) := by
  have locations := call.lower_footprint
  constructor
  · rw [locations.stack]
    exact regionSlice_valid _ 0 32 call.stack.valid (by change 32 ≤ 272; decide)
  · rw [locations.result]
    exact regionSlice_valid _ 96 32 call.stack.valid (by change 128 ≤ 272; decide)
  · rw [locations.left]
    exact regionSlice_valid _ 32 32 call.stack.valid (by change 64 ≤ 272; decide)
  · rw [locations.right]
    exact regionSlice_valid _ 72 32 call.pool.valid (by change 104 ≤ 136; decide)
  · rw [locations.header]
    exact regionSlice_valid _ 0 40 call.pool.valid (by change 40 ≤ 136; decide)
  · rw [locations.stack, locations.result]
    exact regionSlices_disjoint _ 0 32 96 32 call.stack.valid (by decide) (by change 128 ≤ 272; decide)
  · rw [locations.stack, locations.left]
    exact regionSlices_disjoint _ 0 32 32 32 call.stack.valid (by decide) (by change 64 ≤ 272; decide)
  · rw [locations.stack, locations.right]
    exact disjoint_subsets call.stackPool
      (regionSlice_inside _ 0 32 call.stack.valid (by change 32 ≤ 272; decide))
      (regionSlice_inside _ 72 32 call.pool.valid (by change 104 ≤ 136; decide))
  · rw [locations.stack, locations.header]
    exact disjoint_subsets call.stackPool
      (regionSlice_inside _ 0 32 call.stack.valid (by change 32 ≤ 272; decide))
      (regionSlice_inside _ 0 40 call.pool.valid (by change 40 ≤ 136; decide))

end Crypto.Ed25519.ScalarReduce.RISCV64
