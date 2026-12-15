import Proofs.Secp256k1LiftX.RISCVFieldInputs

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.Ed25519.ScalarMul.RISCV64 (reordered reorder_effect reorder_memory nativeGrants)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded aligned_add)
open Crypto.P256.PointLoad.RISCV64 (lift_grants
  fieldRead)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.ModMul.RISCV64 (savedStack constantRegion leftRegion rightRegion resultRegion)

open Crypto.Secp256k1.PointAdd.RISCV64 (fieldRun fieldCode)


theorem target_field (base : BitVec 64) (i : CallIndex) (op : FieldOp)
    (h : (plan i).op = .field op) :
    base + BitVec.ofNat 64 (targetOffset i) = fieldBase base op := by
  unfold targetOffset
  rw [h]
  cases op
  · exact (linked_multiplier base).symm
  · rfl
  · rfl

open Crypto.RISCV64.Linked (Replay)

theorem Invocation.field_grants {base : BitVec 64} {s : CPU} (c : Invocation base s) {u a : CPU} {i : CallIndex} {trace}
    (path : Replay (imagesAt base) s trace a)
    (regs : Registers base s u) (entry : EnteredCall i base u a) (addr : Addresses base s a i)
    (op : FieldOp) : Crypto.AES128CTR.RISCV64.DataGrants (fieldCode op) a := by
  have lhs off (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.read (a.reg 10 + BitVec.ofNat 64 off) .double).permitted a.mem = true := by
    rw [addr.left]
    exact (retain_read path (c.read_slot (plan i).left)).window off align fits
  have rhs off (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.read (a.reg 11 + BitVec.ofNat 64 off) .double).permitted a.mem = true := by
    rw [addr.right]
    exact (retain_read path (c.read_operand (plan i).right)).window off align (by rw [c.storage_valid.width]; exact fits)
  have write off (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.write (a.reg 13 + BitVec.ofNat 64 off) .double).permitted a.mem = true := by
    rw [addr.result]
    exact (retain_write path (c.write_slot (plan i).result)).window off align fits
  have table off (align : off % 8 = 0) (fits : off + 8 ≤ 40) :
      (Access.read (a.reg 12 + BitVec.ofNat 64 off) .double).permitted a.mem = true := by
    rw [addr.table]
    exact (retain_read path (c.table)).window off align (by change off + 8 ≤ 104; omega)
  have saveAddress : savedStack a = (scratch s).base := scratch_address regs entry
  have saveRead off (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.read (savedStack a + BitVec.ofNat 64 off) .double).permitted a.mem = true := by
    rw [saveAddress]
    exact (retain_read path (c.read_scratch)).window off align fits
  have saveWrite off (align : off % 8 = 0) (fits : off + 8 ≤ 32) :
      (Access.write (savedStack a + BitVec.ofNat 64 off) .double).permitted a.mem = true := by
    rw [saveAddress]
    exact (retain_write path (c.write_scratch)).window off align fits
  let leaf : Crypto.Ed25519.ScalarAdd.RISCV64.CallGrants a :=
    ⟨lhs, rhs, fun off align fits => table off align (by omega), write⟩
  cases op with
  | mul =>
    apply lift_grants
    apply nativeGrants
    constructor <;> simp only [savedStack, reorder_memory, reorder_effect] <;>
      first | exact lhs | exact rhs | exact table | exact write | exact saveRead | exact saveWrite
  | add => exact Crypto.Ed25519.ScalarAdd.RISCV64.call_grants leaf
  | sub => exact Crypto.Secp256k1.ModSub.RISCV64.call_grants leaf

end Crypto.Secp256k1.LiftX.RISCV64
