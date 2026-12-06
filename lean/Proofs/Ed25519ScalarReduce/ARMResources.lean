import Proofs.Ed25519ScalarReduce.ARMLowerResult

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.P256.ModMul (Modulus radix)

structure NativeGrants (entry cursor : Arm64.Memory) : Prop where
  read : ∀ p n, entry.canRead p n = true → cursor.canRead p n = true
  write : ∀ p n, entry.canWrite p n = true → cursor.canWrite p n = true

theorem read_block {m : Arm64.Memory} (p : Addr)
    (grant : ∀ off : Nat, off + 8 ≤ 32 → m.canRead (p + BitVec.ofNat 64 off) 8 = true) :
    ReadBlock m p :=
  ⟨by simpa using grant 0 (by decide), grant 8 (by decide), grant 16 (by decide), grant 24 (by decide)⟩

theorem write_block {m : Arm64.Memory} (p : Addr)
    (grant : ∀ off : Nat, off + 8 ≤ 32 → m.canWrite (p + BitVec.ofNat 64 off) 8 = true) :
    WriteBlock m p :=
  ⟨by simpa using grant 0 (by decide), grant 8 (by decide), grant 16 (by decide), grant 24 (by decide)⟩

theorem Invocation.stack_read_block {base : Addr} (call : Invocation base) {m : Arm64.Memory}
    (grants : NativeGrants call.cpu.mem m) (start : Nat) (within : start + 32 ≤ 224) :
    ReadBlock m ((localsRegion call.cpu).base + BitVec.ofNat 64 start) := by
  apply read_block
  intro off fits
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grants.read _ _ (call.stack_access (start + off) 8 (by omega)).1

theorem Invocation.stack_write_block {base : Addr} (call : Invocation base) {m : Arm64.Memory}
    (grants : NativeGrants call.cpu.mem m) (start : Nat) (within : start + 32 ≤ 224) :
    WriteBlock m ((localsRegion call.cpu).base + BitVec.ofNat 64 start) := by
  apply write_block
  intro off fits
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grants.write _ _ (call.stack_access (start + off) 8 (by omega)).2

theorem Invocation.pool_read_block {base : Addr} (call : Invocation base) {m : Arm64.Memory}
    (grants : NativeGrants call.cpu.mem m) (start : Nat) (within : start + 32 ≤ 136) :
    ReadBlock m ((poolRegion base).base + BitVec.ofNat 64 start) := by
  apply read_block
  intro off fits
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grants.read _ _ (caller_region_read _ _ call.pool.valid call.pool.read (start + off) 8 (by
    change start + off + 8 ≤ 136
    omega))

theorem Invocation.output_write_block {base : Addr} (call : Invocation base) {m : Arm64.Memory}
    (grants : NativeGrants call.cpu.mem m) : WriteBlock m (outputRegion call.cpu).base := by
  apply write_block
  intro off fits
  exact grants.write _ _ (caller_region_write _ _ call.outputValid call.outputWrite off 8 fits)

def SamePool (base : Addr) (entry cursor : Arm64.Memory) : Prop :=
  ∀ p, (poolRegion base).Contains p → cursor.cells p = entry.cells p

theorem Invocation.current_pool_limbs {base : Addr} (call : Invocation base) {m : Arm64.Memory}
    (same : SamePool base call.cpu.mem m) (first : Nat) (within : first + 4 ≤ 17) :
    readLimbs m ((poolRegion base).base + BitVec.ofNat 64 (8 * first)) = modulusLimbs first := by
  trans readLimbs call.cpu.mem ((poolRegion base).base + BitVec.ofNat 64 (8 * first))
  · apply limbs_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (caller_region_contains_offset _ call.pool.valid _ (by
      change 8 * first + i.val < 136
      have := i.isLt
      omega))
  · exact call.pool_limbs first within

theorem Invocation.current_inverse {base : Addr} (call : Invocation base) {m : Arm64.Memory}
    (same : SamePool base call.cpu.mem m) :
    m.read64 ((poolRegion base).base + 32#64) = BitVec.ofNat 64 negativeInverse := by
  trans call.cpu.mem.read64 ((poolRegion base).base + 32#64)
  · apply read64_eq_of_cells
    intro i
    rw [← show BitVec.ofNat 64 32 = 32#64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (caller_region_contains_offset _ call.pool.valid _ (by
      change 32 + i.val < 136
      have := i.isLt
      omega))
  · exact (call.poolWords 4).trans (by decide +kernel)

theorem Invocation.actual_modulus {base : Addr} (call : Invocation base) {m : Arm64.Memory}
    (same : SamePool base call.cpu.mem m) :
    (readLimbs m (poolRegion base).base).value = order := by
  simpa [order_words] using congrArg Words.value (call.current_pool_limbs same 0 (by decide))

set_option maxRecDepth 8192 in
theorem Invocation.multiply_operands {base : Addr} (call : Invocation base) (callee : Arm64.State)
    (grants : NativeGrants call.cpu.mem callee.mem)
    (same : SamePool base call.cpu.mem callee.mem)
    (modulus : callee.readReg64 .x2 = (poolRegion base).base)
    (lhs : ReadBlock callee.mem (callee.readReg64 .x0))
    (rhs : ReadBlock callee.mem (callee.readReg64 .x1))
    (reduced : (readLimbs callee.mem (callee.readReg64 .x1)).value < order)
    (output : WriteBlock callee.mem (callee.readReg64 .x3)) : MulInputs callee := by
  refine operands_from_arguments callee lhs rhs ?_ ?_ ?_ output ?_
  · rw [modulus]
    simpa using call.pool_read_block grants 0 (by decide)
  · rw [modulus]
    exact grants.read _ _ (caller_region_read _ _ call.pool.valid call.pool.read 32 8 (by change 32 + 8 ≤ 136; decide))
  · rw [modulus, call.actual_modulus same, call.current_inverse same]
    exact modulus_valid
  · rwa [modulus, call.actual_modulus same]

end Crypto.Ed25519.ScalarReduce.ARM64
