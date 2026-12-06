import Proofs.Ed25519ScalarReduce.RISCVUpperMemory

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Access Addr)
open Crypto.Poly1305.RISCV64 (DataGrants)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.ModMul.RISCV64 (CallGrants savedStack)

private theorem Invocation.upper_stack_read {base : Addr} (call : Invocation base) (start size : Nat)
    (valid : start + size ≤ 272) (align : start % 8 = 0) (off : Nat) (aligned : off % 8 = 0)
    (fits : off + 8 ≤ size) :
    (Access.read ((regionSlice (stackRegion call.cpu) start size).base + BitVec.ofNat 64 off) .double).permitted
      (upperEntry call.cpu).mem = true := by
  exact read_grant _ _ (regionSlice_valid _ _ _ call.stack.valid valid)
    (aligned_add _ start call.stack_base_alignment align)
    (fun p inside => call.upper_can_read p 1
      (call.stack.read p (regionSlice_inside _ _ _ call.stack.valid valid p inside))) off aligned fits

private theorem Invocation.upper_stack_write {base : Addr} (call : Invocation base) (start size : Nat)
    (valid : start + size ≤ 272) (align : start % 8 = 0) (off : Nat) (aligned : off % 8 = 0)
    (fits : off + 8 ≤ size) :
    (Access.write ((regionSlice (stackRegion call.cpu) start size).base + BitVec.ofNat 64 off) .double).permitted
      (upperEntry call.cpu).mem = true := by
  exact write_grant _ _ (regionSlice_valid _ _ _ call.stack.valid valid)
    (aligned_add _ start call.stack_base_alignment align)
    (fun p inside => call.upper_can_write p 1
      (call.stackWrite p (regionSlice_inside _ _ _ call.stack.valid valid p inside))) off aligned fits

private theorem Invocation.upper_pool_read {base : Addr} (call : Invocation base) (start size : Nat)
    (valid : start + size ≤ 136) (align : start % 8 = 0) (off : Nat) (aligned : off % 8 = 0)
    (fits : off + 8 ≤ size) :
    (Access.read ((regionSlice (poolRegion base) start size).base + BitVec.ofNat 64 off) .double).permitted
      (upperEntry call.cpu).mem = true := by
  exact read_grant _ _ (regionSlice_valid _ _ _ call.pool.valid valid)
    (aligned_add _ start call.poolAligned align)
    (fun p inside => call.upper_can_read p 1
      (call.pool.read p (regionSlice_inside _ _ _ call.pool.valid valid p inside))) off aligned fits

attribute [local irreducible] upperEntry ScalarMul.RISCV64.reordered

theorem Invocation.upper_child_grants {base : Addr} (call : Invocation base) :
    CallGrants (ScalarMul.RISCV64.reordered (upperEntry call.cpu)) := by
  have g := call.upper_footprint
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro off aligned fits <;> rw [ScalarMul.RISCV64.reorder_memory]
  · exact (congrArg (fun p : Addr => (Access.read (p + BitVec.ofNat 64 off) .double).permitted
      (upperEntry call.cpu).mem) (congrArg Region.base g.left)).trans
      (call.upper_stack_read 64 32 (by decide) (by decide) off aligned fits)
  · exact (congrArg (fun p : Addr => (Access.read (p + BitVec.ofNat 64 off) .double).permitted
      (upperEntry call.cpu).mem) (congrArg Region.base g.right)).trans
      (call.upper_pool_read 104 32 (by decide) (by decide) off aligned fits)
  · exact (congrArg (fun p : Addr => (Access.read (p + BitVec.ofNat 64 off) .double).permitted
      (upperEntry call.cpu).mem) (congrArg Region.base g.header)).trans
      (call.upper_pool_read 0 40 (by decide) (by decide) off aligned fits)
  · exact (congrArg (fun p : Addr => (Access.write (p + BitVec.ofNat 64 off) .double).permitted
      (upperEntry call.cpu).mem) (congrArg Region.base g.result)).trans
      (call.upper_stack_write 128 32 (by decide) (by decide) off aligned fits)
  · exact (congrArg (fun p : Addr => (Access.read (p + BitVec.ofNat 64 off) .double).permitted
      (upperEntry call.cpu).mem) (congrArg Region.base g.stack)).trans
      (call.upper_stack_read 0 32 (by decide) (by decide) off aligned fits)
  · exact (congrArg (fun p : Addr => (Access.write (p + BitVec.ofNat 64 off) .double).permitted
      (upperEntry call.cpu).mem) (congrArg Region.base g.stack)).trans
      (call.upper_stack_write 0 32 (by decide) (by decide) off aligned fits)

theorem Invocation.upper_grants {base : Addr} (call : Invocation base) :
    DataGrants ScalarMul.RISCV64.program (upperEntry call.cpu) :=
  ScalarMul.RISCV64.nativeGrants _ call.upper_child_grants

end Crypto.Ed25519.ScalarReduce.RISCV64
