import Proofs.Secp256k1LiftX.X86PowerBounds
import Proofs.Secp256k1LiftX.X86Leaf

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable)

theorem Invocation.read_slot {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) (j : Slot) :
    Readable ((work s).slot j) a := by
  refine ⟨c.work_valid.slot j, fun p hit => ?_⟩
  have inside := c.work_valid.slot_inside j p hit
  cases h : j.owner <;> rw [h] at inside
  · exact c.stackRead.read p (c.storage_valid.locals p inside)
  · exact c.outputRead.read p inside

theorem Invocation.write_slot {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) (j : Slot) :
    Writable ((work s).slot j) a := by
  refine ⟨c.work_valid.slot j, fun p hit => ?_⟩
  have inside := c.work_valid.slot_inside j p hit
  cases h : j.owner <;> rw [h] at inside
  · exact c.stackWrite.write p (c.storage_valid.locals p inside)
  · exact c.output.write p inside

theorem Invocation.read_operand {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) (operand : Operand) :
    Readable ((storage base s).operand operand) a := by
  cases operand with
  | slot j => exact c.read_slot j
  | seven => exact c.seven
  | exponent => exact c.exp
  | encoding =>
    refine ⟨c.storage_valid.operand .encoding, fun p hit => ?_⟩
    exact c.table.read p (regionSlice_inside (modulusTable base) 72 32 c.table.extent
      (by change 72 + 32 ≤ 104; decide) p hit)

def scratch (s : Cpu) := regionSlice (stackBuffer s) 160 48

theorem Invocation.scratch_valid {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) : (scratch s).Valid :=
  regionSlice_valid _ _ _ c.stackRead.extent (by change 160 + 48 ≤ 464; decide)

theorem Invocation.scratch_nested {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) (p : BitVec 64) (hit : (scratch s).Contains p) :
    (nestedStack s).Contains p := by
  have fit : (stackBuffer s).base.toNat + 464 ≤ 2^64 := c.stackRead.extent
  unfold scratch regionSlice Region.Contains at hit
  unfold nestedStack regionSlice Region.Contains
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hit ⊢
  omega

theorem Invocation.read_scratch {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    Readable (scratch s) a :=
  ⟨c.scratch_valid, fun p hit =>
    c.stackRead.read p (c.storage_valid.nested p (c.scratch_nested p hit))⟩

theorem Invocation.write_scratch {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    Writable (scratch s) a :=
  ⟨c.scratch_valid, fun p hit =>
    c.stackWrite.write p (c.storage_valid.nested p (c.scratch_nested p hit))⟩

end Crypto.Secp256k1.LiftX.X86_64
