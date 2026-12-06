import Proofs.Ed25519ScalarReduce.RISCVLowerMemory
import Proofs.Ed25519ScalarMul.RISCV64Grants

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.P256.ModMul.RISCV64 (CallGrants savedStack)
open Crypto.RISCV64 (Access Addr Width)
open Crypto.Poly1305.RISCV64 (DataGrants)

theorem aligned_add (start : Addr) (off : Nat) (a : start.toNat % 8 = 0) (b : off % 8 = 0) :
    (start + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Invocation.stack_base_alignment {base : Addr} (call : Invocation base) :
    (stackRegion call.cpu).base.toNat % 8 = 0 := by
  have aligned := call.alignedStack
  change (call.cpu.reg 2 - 272#64).toNat % 8 = 0
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  omega

theorem read_grant (m : Crypto.RISCV64.Memory) (r : Region) (valid : r.Valid) (align : r.base.toNat % 8 = 0)
    (read : ∀ p, r.Contains p → m.canRead p 1 = true) (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨aligned_add r.base off align aligned, caller_region_read _ _ valid read off 8 fits⟩

theorem write_grant (m : Crypto.RISCV64.Memory) (r : Region) (valid : r.Valid) (align : r.base.toNat % 8 = 0)
    (write : ∀ p, r.Contains p → m.canWrite p 1 = true) (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨aligned_add r.base off align aligned, caller_region_write _ _ valid write off 8 fits⟩

attribute [local irreducible] lowerEntry beforeLower copied ScalarMul.RISCV64.reordered

private theorem Invocation.frame_read {base : Addr} (call : Invocation base) (off len : Nat)
    (fits : off + len ≤ 272) (p : Addr) (hit : (regionSlice (stackRegion call.cpu) off len).Contains p) :
    (lowerEntry call.cpu).mem.canRead p 1 = true :=
  call.lower_can_read p 1 (call.stack.read p (regionSlice_inside _ off len call.stack.valid fits p hit))

private theorem Invocation.frame_write {base : Addr} (call : Invocation base) (off len : Nat)
    (fits : off + len ≤ 272) (p : Addr) (hit : (regionSlice (stackRegion call.cpu) off len).Contains p) :
    (lowerEntry call.cpu).mem.canWrite p 1 = true :=
  call.lower_can_write p 1 (call.stackWrite p (regionSlice_inside _ off len call.stack.valid fits p hit))

private theorem Invocation.table_read {base : Addr} (call : Invocation base) (off len : Nat)
    (fits : off + len ≤ 136) (p : Addr) (hit : (regionSlice (poolRegion base) off len).Contains p) :
    (lowerEntry call.cpu).mem.canRead p 1 = true :=
  call.lower_can_read p 1 (call.pool.read p (regionSlice_inside _ off len call.pool.valid fits p hit))

private theorem Invocation.lower_left {base : Addr} (call : Invocation base) (off : Nat)
    (aligned : off % 8 = 0) (fits : off + 8 ≤ 32) :
    let t := ScalarMul.RISCV64.reordered (lowerEntry call.cpu)
    (Access.read (t.reg 11 + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  let r := regionSlice (stackRegion call.cpu) 32 32
  have geometry := call.lower_footprint.left
  have valid : r.Valid := regionSlice_valid _ 32 32 call.stack.valid (by change 64 ≤ 272; decide)
  have align : r.base.toNat % 8 = 0 := aligned_add _ 32 call.stack_base_alignment (by decide)
  have grant := read_grant (lowerEntry call.cpu).mem r valid align (call.frame_read 32 32 (by decide)) off aligned fits
  change (Access.read ((ScalarMul.RISCV64.reordered (lowerEntry call.cpu)).reg 11 + BitVec.ofNat 64 off) .double).permitted
    (ScalarMul.RISCV64.reordered (lowerEntry call.cpu)).mem = true
  rw [ScalarMul.RISCV64.reorder_memory]
  exact (congrArg (fun address : Addr => (Access.read (address + BitVec.ofNat 64 off) .double).permitted (lowerEntry call.cpu).mem)
    (congrArg Region.base geometry)).trans grant

private theorem Invocation.lower_right {base : Addr} (call : Invocation base) (off : Nat)
    (aligned : off % 8 = 0) (fits : off + 8 ≤ 32) :
    let t := ScalarMul.RISCV64.reordered (lowerEntry call.cpu)
    (Access.read (t.reg 12 + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  let r := regionSlice (poolRegion base) 72 32
  have geometry := call.lower_footprint.right
  have valid : r.Valid := regionSlice_valid _ 72 32 call.pool.valid (by change 104 ≤ 136; decide)
  have align : r.base.toNat % 8 = 0 := aligned_add _ 72 call.poolAligned (by decide)
  have grant := read_grant (lowerEntry call.cpu).mem r valid align (call.table_read 72 32 (by decide)) off aligned fits
  change (Access.read ((ScalarMul.RISCV64.reordered (lowerEntry call.cpu)).reg 12 + BitVec.ofNat 64 off) .double).permitted
    (ScalarMul.RISCV64.reordered (lowerEntry call.cpu)).mem = true
  rw [ScalarMul.RISCV64.reorder_memory]
  exact (congrArg (fun address : Addr => (Access.read (address + BitVec.ofNat 64 off) .double).permitted (lowerEntry call.cpu).mem)
    (congrArg Region.base geometry)).trans grant

private theorem Invocation.lower_table {base : Addr} (call : Invocation base) (off : Nat)
    (aligned : off % 8 = 0) (fits : off + 8 ≤ 40) :
    let t := ScalarMul.RISCV64.reordered (lowerEntry call.cpu)
    (Access.read (t.reg 13 + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  let r := regionSlice (poolRegion base) 0 40
  have geometry := call.lower_footprint.header
  have valid : r.Valid := regionSlice_valid _ 0 40 call.pool.valid (by change 40 ≤ 136; decide)
  have align : r.base.toNat % 8 = 0 := aligned_add _ 0 call.poolAligned (by decide)
  have grant := read_grant (lowerEntry call.cpu).mem r valid align (call.table_read 0 40 (by decide)) off aligned fits
  change (Access.read ((ScalarMul.RISCV64.reordered (lowerEntry call.cpu)).reg 13 + BitVec.ofNat 64 off) .double).permitted
    (ScalarMul.RISCV64.reordered (lowerEntry call.cpu)).mem = true
  rw [ScalarMul.RISCV64.reorder_memory]
  exact (congrArg (fun address : Addr => (Access.read (address + BitVec.ofNat 64 off) .double).permitted (lowerEntry call.cpu).mem)
    (congrArg Region.base geometry)).trans grant

private theorem Invocation.lower_result {base : Addr} (call : Invocation base) (off : Nat)
    (aligned : off % 8 = 0) (fits : off + 8 ≤ 32) :
    let t := ScalarMul.RISCV64.reordered (lowerEntry call.cpu)
    (Access.write (t.reg 10 + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  let r := regionSlice (stackRegion call.cpu) 96 32
  have geometry := call.lower_footprint.result
  have valid : r.Valid := regionSlice_valid _ 96 32 call.stack.valid (by change 128 ≤ 272; decide)
  have align : r.base.toNat % 8 = 0 := aligned_add _ 96 call.stack_base_alignment (by decide)
  have grant := write_grant (lowerEntry call.cpu).mem r valid align (call.frame_write 96 32 (by decide)) off aligned fits
  change (Access.write ((ScalarMul.RISCV64.reordered (lowerEntry call.cpu)).reg 10 + BitVec.ofNat 64 off) .double).permitted
    (ScalarMul.RISCV64.reordered (lowerEntry call.cpu)).mem = true
  rw [ScalarMul.RISCV64.reorder_memory]
  exact (congrArg (fun address : Addr => (Access.write (address + BitVec.ofNat 64 off) .double).permitted (lowerEntry call.cpu).mem)
    (congrArg Region.base geometry)).trans grant

private theorem Invocation.lower_stackRead {base : Addr} (call : Invocation base) (off : Nat)
    (aligned : off % 8 = 0) (fits : off + 8 ≤ 32) :
    let t := ScalarMul.RISCV64.reordered (lowerEntry call.cpu)
    (Access.read (savedStack t + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  let r := regionSlice (stackRegion call.cpu) 0 32
  have geometry := call.lower_footprint.stack
  have valid : r.Valid := regionSlice_valid _ 0 32 call.stack.valid (by change 32 ≤ 272; decide)
  have align : r.base.toNat % 8 = 0 := aligned_add _ 0 call.stack_base_alignment (by decide)
  have grant := read_grant (lowerEntry call.cpu).mem r valid align (call.frame_read 0 32 (by decide)) off aligned fits
  change (Access.read (savedStack (ScalarMul.RISCV64.reordered (lowerEntry call.cpu)) + BitVec.ofNat 64 off) .double).permitted
    (ScalarMul.RISCV64.reordered (lowerEntry call.cpu)).mem = true
  rw [ScalarMul.RISCV64.reorder_memory]
  exact (congrArg (fun address : Addr => (Access.read (address + BitVec.ofNat 64 off) .double).permitted (lowerEntry call.cpu).mem)
    (congrArg Region.base geometry)).trans grant

private theorem Invocation.lower_stackWrite {base : Addr} (call : Invocation base) (off : Nat)
    (aligned : off % 8 = 0) (fits : off + 8 ≤ 32) :
    let t := ScalarMul.RISCV64.reordered (lowerEntry call.cpu)
    (Access.write (savedStack t + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  let r := regionSlice (stackRegion call.cpu) 0 32
  have geometry := call.lower_footprint.stack
  have valid : r.Valid := regionSlice_valid _ 0 32 call.stack.valid (by change 32 ≤ 272; decide)
  have align : r.base.toNat % 8 = 0 := aligned_add _ 0 call.stack_base_alignment (by decide)
  have grant := write_grant (lowerEntry call.cpu).mem r valid align (call.frame_write 0 32 (by decide)) off aligned fits
  change (Access.write (savedStack (ScalarMul.RISCV64.reordered (lowerEntry call.cpu)) + BitVec.ofNat 64 off) .double).permitted
    (ScalarMul.RISCV64.reordered (lowerEntry call.cpu)).mem = true
  rw [ScalarMul.RISCV64.reorder_memory]
  exact (congrArg (fun address : Addr => (Access.write (address + BitVec.ofNat 64 off) .double).permitted (lowerEntry call.cpu).mem)
    (congrArg Region.base geometry)).trans grant

theorem Invocation.lower_child_grants {base : Addr} (call : Invocation base) :
    CallGrants (ScalarMul.RISCV64.reordered (lowerEntry call.cpu)) :=
  ⟨call.lower_left, call.lower_right, call.lower_table, call.lower_result,
    call.lower_stackRead, call.lower_stackWrite⟩

theorem Invocation.lower_grants {base : Addr} (call : Invocation base) :
    DataGrants ScalarMul.RISCV64.program (lowerEntry call.cpu) :=
  ScalarMul.RISCV64.nativeGrants _ call.lower_child_grants

end Crypto.Ed25519.ScalarReduce.RISCV64
