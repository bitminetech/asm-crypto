import Proofs.Secp256k1LiftX.ARMWindows

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointAdd.ARM64 (fieldCode fieldAccess)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)
open Crypto.Secp256k1.ModPow.ARM64 (readable_block writable_block)
open Crypto.ARM64.Imported (caller_region_read)

theorem Invocation.field_access {base : BitVec 64} {s : State} (c : Invocation base s) {u v : State} {i : CallIndex}
    (e : Engine base s u (before (keyX s) i)) (entry : EnteredCall i base u v)
    (addr : Addresses base s v i) (op : FieldOp) {trace}
    (path : LinkedExecution (imageAt base) s trace v) : fieldAccess op v := by
  have val := addr.values (c.prepared e entry)
  have leftRead : ReadBlock v.mem (v.readReg64 .x0) := by
    rw [addr.left]
    have g := retains_readable path _ (c.read_slot (plan i).left)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      readable_block _ _ 0 g.valid g.read (by change 0 + 32 ≤ 32; decide)
  have rightRead : ReadBlock v.mem (v.readReg64 .x1) := by
    rw [addr.right]
    have g := retains_readable path _ (c.read_operand (plan i).right)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      readable_block _ _ 0 g.valid g.read (by rw [c.storage_valid.width])
  have table := retains_readable path _ c.table
  have modulusRead : ReadBlock v.mem (v.readReg64 .x2) := by
    rw [addr.table]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      readable_block _ _ 0 table.valid table.read (by change 0 + 32 ≤ 104; decide)
  have outputWrite : WriteBlock v.mem (v.readReg64 .x3) := by
    rw [addr.result]
    have g := retains_writable path _ (c.write_slot (plan i).result)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      writable_block _ _ 0 g.valid g.write (by change 0 + 32 ≤ 32; decide)
  have baseAccess : Crypto.Ed25519.ScalarAdd.ARM64.Access v :=
    ⟨⟨leftRead.first, leftRead.second, leftRead.third, leftRead.fourth⟩,
      ⟨rightRead.first, rightRead.second, rightRead.third, rightRead.fourth⟩,
      ⟨modulusRead.first, modulusRead.second, modulusRead.third, modulusRead.fourth⟩,
      ⟨outputWrite.first, outputWrite.second, outputWrite.third, outputWrite.fourth⟩⟩
  cases op with
  | add => exact baseAccess
  | sub => exact baseAccess
  | mul =>
    have inverseRead : v.mem.canRead (v.readReg64 .x2 + 32#64) 8 = true := by
      rw [addr.table]
      exact caller_region_read _ _ table.valid table.read 32 8 (by change 32 + 8 ≤ 104; decide)
    have rightReduced : (readLimbs v.mem (v.readReg64 .x1)).value < (readLimbs v.mem (v.readReg64 .x2)).value := by
      rw [val.rightWord,val.modulus]; exact val.rightBound
    obtain ⟨dest, l, r, m, mem, _, _⟩ := Crypto.Ed25519.ScalarMul.ARM64.reorder_effect v
    constructor
    · rw [mem, l]; exact leftRead
    · rw [mem, r]; exact rightRead
    · rw [mem, m]; exact modulusRead
    · rw [mem, m]; exact inverseRead
    · rw [Crypto.P256.ModMul.ARM64.inverse, mem, m, val.modulus, val.inverse]
      constructor <;> decide +kernel
    · rw [mem, dest]; exact outputWrite
    · rw [mem, r, m]; exact rightReduced

end Crypto.Secp256k1.LiftX.ARM64
