import Proofs.Secp256k1LiftX.ARMPowerBounds
import Proofs.Secp256k1LiftX.ARMLeaf

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.P256.PointLoad.ARM64 (Readable Writable)

theorem Invocation.read_slot {base : BitVec 64} {s : State} (c : Invocation base s) (j : Slot) :
    Readable s.mem ((work s).slot j) := by
  refine ⟨c.work_valid.slot j, fun p hit => ?_⟩
  have inside := c.work_valid.slot_inside j p hit
  cases h : j.owner <;> rw [h] at inside
  · exact c.stackRead.read p (c.storage_valid.locals p inside)
  · exact c.resultReadable.read p inside

theorem Invocation.write_slot {base : BitVec 64} {s : State} (c : Invocation base s) (j : Slot) :
    Writable s.mem ((work s).slot j) := by
  refine ⟨c.work_valid.slot j, fun p hit => ?_⟩
  have inside := c.work_valid.slot_inside j p hit
  cases h : j.owner <;> rw [h] at inside
  · exact c.stackWrite.write p (c.storage_valid.locals p inside)
  · exact c.output.write p inside

theorem Invocation.read_operand {base : BitVec 64} {s : State} (c : Invocation base s) (operand : Operand) :
    Readable s.mem ((storage base s).operand operand) := by
  cases operand with
  | slot j => exact c.read_slot j
  | seven => exact c.seven
  | exponent => exact c.exponent
  | encoding =>
    refine ⟨c.storage_valid.operand .encoding, fun p hit => ?_⟩
    exact c.table.read p (regionSlice_inside (modulusTable base) 72 32 c.table.valid
      (by change 72 + 32 ≤ 104; decide) p hit)

end Crypto.Secp256k1.LiftX.ARM64
