import Proofs.Ed25519ScalarReduce.RISCVFinalEntry

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.RISCV64 (CPU Addr)
open Crypto.P256.ModMul.RISCV64 (Footprints)

local notation "reordered" => ScalarMul.RISCV64.reordered

structure FinalFootprint (base : Addr) (cpu : CPU) : Prop where
  stack : Crypto.P256.ModMul.RISCV64.stackRegion (reordered (finalEntry cpu)) = regionSlice (stackRegion cpu) 0 32
  left : Crypto.P256.ModMul.RISCV64.leftRegion (reordered (finalEntry cpu)) = regionSlice (stackRegion cpu) 32 32
  right : Crypto.P256.ModMul.RISCV64.rightRegion (reordered (finalEntry cpu)) = regionSlice (stackRegion cpu) 64 32
  table : ScalarMul.RISCV64.modulusRegion (finalEntry cpu) = poolRegion base
  header : Crypto.P256.ModMul.RISCV64.constantRegion (reordered (finalEntry cpu)) = regionSlice (poolRegion base) 0 40
  result : Crypto.P256.ModMul.RISCV64.resultRegion (reordered (finalEntry cpu)) = outputRegion cpu

attribute [local irreducible] beforeFinal finalEntry afterSum

theorem Invocation.final_footprint {base : Addr} (call : Invocation base) : FinalFootprint base call.cpu := by
  let s := finalEntry call.cpu
  have args := call.final_inputs
  have localsBase : (localRegion call.cpu).base = (stackRegion call.cpu).base + 32#64 := rfl
  have stack : (reordered s).reg 2 = (localRegion call.cpu).base := by
    rw [ScalarMul.RISCV64.reorder_effect]
    exact args.stack
  have left : (reordered s).reg 11 = (localRegion call.cpu).base := by
    rw [ScalarMul.RISCV64.reorder_effect]
    exact args.left
  have right : (reordered s).reg 12 = (localRegion call.cpu).base + 32#64 := by
    rw [ScalarMul.RISCV64.reorder_effect]
    exact args.right
  have table : (reordered s).reg 13 = (poolRegion base).base := by
    rw [ScalarMul.RISCV64.reorder_effect]
    exact args.table
  have result : (reordered s).reg 10 = call.cpu.reg 11 := by
    rw [ScalarMul.RISCV64.reorder_effect]
    exact args.result
  constructor
  · change (⟨(reordered s).reg 2 - 32#64, 32⟩ : Region) = regionSlice (stackRegion call.cpu) 0 32
    rw [stack, localsBase, BitVec.add_sub_cancel]
    simp only [regionSlice, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  · exact congrArg (fun p : Addr => (⟨p, 32⟩ : Region)) (left.trans localsBase)
  · change (⟨(reordered s).reg 12, 32⟩ : Region) = regionSlice (stackRegion call.cpu) 64 32
    rw [right, localsBase]
    have shift : (stackRegion call.cpu).base + 32#64 + 32#64 = (stackRegion call.cpu).base + 64#64 := by bv_omega
    exact congrArg (fun p : Addr => (⟨p, 32⟩ : Region)) shift
  · exact congrArg (fun p : Addr => (⟨p, 136⟩ : Region)) table
  · change (⟨(reordered s).reg 13, 40⟩ : Region) = regionSlice (poolRegion base) 0 40
    rw [table]
    simp only [regionSlice, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  · exact congrArg (fun p : Addr => (⟨p, 32⟩ : Region)) result

theorem Invocation.final_regions {base : Addr} (call : Invocation base) : Footprints (reordered (finalEntry call.cpu)) := by
  have g := call.final_footprint
  refine ⟨?_, g.result ▸ call.outputValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g.stack]
    exact regionSlice_valid _ 0 32 call.stack.valid (by change 32 ≤ 272; decide)
  · rw [g.left]
    exact regionSlice_valid _ 32 32 call.stack.valid (by change 64 ≤ 272; decide)
  · rw [g.right]
    exact regionSlice_valid _ 64 32 call.stack.valid (by change 96 ≤ 272; decide)
  · rw [g.header]
    exact regionSlice_valid _ 0 40 call.pool.valid (by change 40 ≤ 136; decide)
  · rw [g.stack, g.result]
    exact disjoint_subsets call.stackOutput
      (regionSlice_inside _ 0 32 call.stack.valid (by change 32 ≤ 272; decide)) (fun _ h => h)
  · rw [g.stack, g.left]
    exact regionSlices_disjoint _ 0 32 32 32 call.stack.valid (by decide) (by change 64 ≤ 272; decide)
  · rw [g.stack, g.right]
    exact regionSlices_disjoint _ 0 32 64 32 call.stack.valid (by decide) (by change 96 ≤ 272; decide)
  · rw [g.stack, g.header]
    exact disjoint_subsets call.stackPool
      (regionSlice_inside _ 0 32 call.stack.valid (by change 32 ≤ 272; decide))
      (regionSlice_inside _ 0 40 call.pool.valid (by change 40 ≤ 136; decide))

end Crypto.Ed25519.ScalarReduce.RISCV64
