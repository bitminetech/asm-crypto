import Proofs.Secp256k1LiftX.RISCVPowerBounds
import Proofs.Secp256k1LiftX.RISCVLeaf

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.Secp256k1.ModPow.RISCV64 (Readable Writable)
open Crypto.Poly1305.RISCV64 (aligned_add)

theorem Invocation.slot_aligned {base : BitVec 64} {s : CPU} (c : Invocation base s) (j : Slot) :
    ((work s).slot j).base.toNat % 8 = 0 := by
  have off : (BitVec.ofNat 64 j.offset).toNat % 8 = 0 := by cases j <;> decide +kernel
  apply aligned_add _ _ _ off
  cases j.owner
  · exact aligned_add _ (240#64) c.stackRead.aligned (by decide)
  · exact c.output.aligned

theorem Invocation.read_slot {base : BitVec 64} {s : CPU} (c : Invocation base s) (j : Slot) :
    Readable s.mem ((work s).slot j) := by
  refine ⟨c.work_valid.slot j, c.slot_aligned j, fun p hit => ?_⟩
  have inside := c.work_valid.slot_inside j p hit
  cases h : j.owner <;> rw [h] at inside
  · exact c.stackRead.bytes p (c.storage_valid.locals p inside)
  · exact c.outputRead.bytes p inside

theorem Invocation.write_slot {base : BitVec 64} {s : CPU} (c : Invocation base s) (j : Slot) :
    Writable s.mem ((work s).slot j) := by
  refine ⟨c.work_valid.slot j, c.slot_aligned j, fun p hit => ?_⟩
  have inside := c.work_valid.slot_inside j p hit
  cases h : j.owner <;> rw [h] at inside
  · exact c.stackWrite.bytes p (c.storage_valid.locals p inside)
  · exact c.output.bytes p inside

theorem Invocation.read_operand {base : BitVec 64} {s : CPU} (c : Invocation base s) (operand : Operand) :
    Readable s.mem ((storage base s).operand operand) := by
  cases operand with
  | slot j => exact c.read_slot j
  | seven => exact c.seven
  | exponent => exact c.exp
  | encoding =>
    refine ⟨c.storage_valid.operand .encoding, aligned_add _ (72#64) c.table.aligned (by decide), fun p hit => ?_⟩
    exact c.table.bytes p (regionSlice_inside (modulusTable base) 72 32 c.table.extent
      (by change 72 + 32 ≤ 104; decide) p hit)

def scratch (s : CPU) := regionSlice (stackBuffer s) 208 32

theorem Invocation.scratch_valid {base : BitVec 64} {s : CPU} (c : Invocation base s) : (scratch s).Valid :=
  regionSlice_valid _ _ _ c.stackRead.extent (by change 208 + 32 ≤ 544; decide)

theorem Invocation.scratch_nested {base : BitVec 64} {s : CPU} (c : Invocation base s) (p : BitVec 64) (hit : (scratch s).Contains p) :
    (nestedStack s).Contains p := by
  have fit : (stackBuffer s).base.toNat + 544 ≤ 2^64 := c.stackRead.extent
  unfold scratch regionSlice Region.Contains at hit
  unfold nestedStack regionSlice Region.Contains
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hit ⊢
  omega

theorem Invocation.read_scratch {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    Readable s.mem (scratch s) :=
  ⟨c.scratch_valid, aligned_add _ (208#64) c.stackRead.aligned (by decide), fun p hit =>
    c.stackRead.bytes p (c.storage_valid.nested p (c.scratch_nested p hit))⟩

theorem Invocation.write_scratch {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    Writable s.mem (scratch s) :=
  ⟨c.scratch_valid, aligned_add _ (208#64) c.stackRead.aligned (by decide), fun p hit =>
    c.stackWrite.bytes p (c.storage_valid.nested p (c.scratch_nested p hit))⟩

end Crypto.Secp256k1.LiftX.RISCV64
