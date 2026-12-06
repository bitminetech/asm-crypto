import Proofs.Ed25519ScalarReduce.RISCVUpperGeometry

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Crypto.Baseline
open Crypto.RISCV64 (Addr)
open Crypto.Poly1305.RISCV64 (loaded execute_perm execute_grants)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canExec_cells_eq)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice_inside)

attribute [local irreducible] upperEntry lowerEntry

theorem Invocation.upper_parent_unchanged {base : Addr} (call : Invocation base) (p : Addr)
    (outside : ¬ (stackRegion call.cpu).Contains p) :
    (upperEntry call.cpu).mem.cells p = call.cpu.mem.cells p := by
  obtain ⟨_, body⟩ := call.lower_run
  have layout := call.lower_footprint
  have noStack : ¬ (Crypto.P256.ModMul.RISCV64.stackRegion (ScalarMul.RISCV64.reordered (lowerEntry call.cpu))).Contains p := by
    rw [layout.stack]
    exact fun h => outside (regionSlice_inside _ 0 32 call.stack.valid (by change 32 ≤ 272; decide) p h)
  have noResult : ¬ (Crypto.P256.ModMul.RISCV64.resultRegion (ScalarMul.RISCV64.reordered (lowerEntry call.cpu))).Contains p := by
    rw [layout.result]
    exact fun h => outside (regionSlice_inside _ 96 32 call.stack.valid (by change 128 ≤ 272; decide) p h)
  rw [call.upper_inputs.memory]
  exact (body.preserves_cell (call := call) p noStack noResult).trans (call.lower_unchanged p outside)

theorem Invocation.upper_can_read {base : Addr} (call : Invocation base) (p : Addr) (len : Nat)
    (allowed : call.cpu.mem.canRead p len = true) : (upperEntry call.cpu).mem.canRead p len = true := by
  rw [call.upper_inputs.memory]
  exact (execute_grants ScalarMul.RISCV64.program (lowerEntry call.cpu) p len).2
    (call.lower_can_read p len allowed)

theorem Invocation.upper_can_write {base : Addr} (call : Invocation base) (p : Addr) (len : Nat)
    (allowed : call.cpu.mem.canWrite p len = true) : (upperEntry call.cpu).mem.canWrite p len = true := by
  rw [call.upper_inputs.memory]
  exact (execute_grants ScalarMul.RISCV64.program (lowerEntry call.cpu) p len).1.trans
    (call.lower_can_write p len allowed)

theorem Invocation.upper_permissions {base : Addr} (call : Invocation base) (p : Addr) :
    (upperEntry call.cpu).mem.perm p = call.cpu.mem.perm p := by
  rw [call.upper_inputs.memory]
  exact (execute_perm ScalarMul.RISCV64.program (lowerEntry call.cpu) p).trans (call.lower_permissions p)

theorem Invocation.upper_pool_word {base : Addr} (call : Invocation base) (i : Fin 17) :
    (upperEntry call.cpu).mem.read64 ((poolRegion base).base + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 modulusWords[i.val]! := by
  refine Eq.trans ?_ (call.poolWords i)
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have inPool := caller_region_contains_offset _ call.pool.valid (8 * i.val + j) (by
    change 8 * i.val + j.val < 136
    have hi := i.isLt
    have hj := j.isLt
    omega)
  exact call.upper_parent_unchanged _ (fun hit => call.stackPool _ ⟨hit, inPool⟩)

theorem Invocation.upper_code {base : Addr} (call : Invocation base) (text : Text) :
    loaded text.bytes (text.address base) (upperEntry call.cpu) := by
  intro i inside
  have byteInText : (text.region base).Contains (text.address base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ (call.codeValid text) i (by
      change i < Crypto.Keccak256.byteLength text.bytes + 2
      omega)
  have same := read8_of_cell _ (call.upper_parent_unchanged _ (fun hit => call.stackCode text _ ⟨hit, byteInText⟩))
  exact (congrArg UInt8.ofBitVec same).trans (call.code text i inside)

theorem Invocation.upper_executable {base : Addr} (call : Invocation base) (text : Text) :
    (upperEntry call.cpu).mem.canExec (text.address base) (text.region base).bytes = true := by
  refine (canExec_cells_eq _ _ _ _ ?_).trans (call.executable text)
  intro i within
  have byteInText := caller_region_contains_offset _ (call.codeValid text) i within
  exact call.upper_parent_unchanged _ (fun hit => call.stackCode text _ ⟨hit, byteInText⟩)

end Crypto.Ed25519.ScalarReduce.RISCV64
