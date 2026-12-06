import Proofs.Ed25519ScalarReduce.RISCVLowerGeometry

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell canExec_cells_eq)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_canRead writeWords_canWrite writeWords_perm read64_eq_of_cells)
open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (execute loaded savedBase)

private theorem Invocation.captured_unchanged {base : Addr} (call : Invocation base) (p : Addr)
    (outside : ¬ (stackRegion call.cpu).Contains p) :
    (captured call.cpu).mem.cells p = call.cpu.mem.cells p := by
  let save := savedRegion call.cpu
  have valid : save.Valid := by
    rw [show save = regionSlice (stackRegion call.cpu) 160 104 from saved_slice call.cpu]
    exact regionSlice_valid _ 160 104 call.stack.valid (by change 264 ≤ 272; decide)
  have away : ¬ save.Contains p := by
    rw [show save = regionSlice (stackRegion call.cpu) 160 104 from saved_slice call.cpu]
    exact fun hit => outside (regionSlice_inside _ 160 104 call.stack.valid (by change 264 ≤ 272; decide) p hit)
  rw [call.captured_fields.memory]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ valid p away)

attribute [local irreducible] lowerEntry beforeLower

theorem Invocation.lower_memory {base : Addr} (call : Invocation base) :
    let capturedCPU := captured call.cpu
    (lowerEntry call.cpu).mem = writeWords capturedCPU.mem (localRegion call.cpu).base
      (fun i => capturedCPU.mem.read64 (sourceAddress capturedCPU i)) 8 := by
  let s := captured call.cpu
  rw [call.lower_inputs.memory]
  change (execute (snapshots 8) s).mem = _
  rw [snapshots_memory s call.copies_separate, call.captured_fields.stack]

theorem Invocation.lower_unchanged {base : Addr} (call : Invocation base) (p : Addr)
    (outside : ¬ (stackRegion call.cpu).Contains p) :
    (lowerEntry call.cpu).mem.cells p = call.cpu.mem.cells p := by
  have localMissing : ¬ (localRegion call.cpu).Contains p := fun hit => outside (call.locals_inside p hit)
  have localDistance := caller_outside_delta _ call.locals_valid p localMissing
  rw [call.lower_memory]
  exact (writeWords_outside _ _ _ _ _ ((by decide : 64 ≤ 128).trans localDistance)).trans
    (call.captured_unchanged p outside)

theorem Invocation.lower_can_read {base : Addr} (call : Invocation base) (p : Addr) (size : Nat)
    (readable : call.cpu.mem.canRead p size = true) : (lowerEntry call.cpu).mem.canRead p size = true := by
  have original : (captured call.cpu).mem.canRead p size = true := by
    rw [call.captured_fields.memory]
    exact writeWords_canRead _ _ _ _ _ _ readable
  rw [call.lower_memory]
  exact writeWords_canRead _ _ _ _ _ _ original

theorem Invocation.lower_can_write {base : Addr} (call : Invocation base) (p : Addr) (size : Nat)
    (writable : call.cpu.mem.canWrite p size = true) : (lowerEntry call.cpu).mem.canWrite p size = true := by
  rw [call.lower_memory, writeWords_canWrite, call.captured_fields.memory, writeWords_canWrite]
  exact writable

theorem Invocation.lower_permissions {base : Addr} (call : Invocation base) (p : Addr) :
    (lowerEntry call.cpu).mem.perm p = call.cpu.mem.perm p := by
  rw [call.lower_memory, writeWords_perm, call.captured_fields.memory, writeWords_perm]

theorem Invocation.lower_pool_word {base : Addr} (call : Invocation base) (i : Fin 17) :
    (lowerEntry call.cpu).mem.read64 ((poolRegion base).base + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 modulusWords[i.val]! := by
  refine Eq.trans ?_ (call.poolWords i)
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have inPool := caller_region_contains_offset _ call.pool.valid (8 * i.val + j.val) (by
    change 8 * i.val + j.val < 136
    have hi := i.isLt
    have hj := j.isLt
    omega)
  exact call.lower_unchanged _ (fun hit => call.stackPool _ ⟨hit, inPool⟩)

theorem Invocation.lower_code {base : Addr} (call : Invocation base) (text : Text) :
    loaded text.bytes (text.address base) (lowerEntry call.cpu) := by
  intro i inside
  have byteInText : (text.region base).Contains (text.address base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ (call.codeValid text) i (by
      change i < Crypto.Keccak256.byteLength text.bytes + 2
      omega)
  have same := read8_of_cell _ (call.lower_unchanged _ (fun hit => call.stackCode text _ ⟨hit, byteInText⟩))
  exact (congrArg UInt8.ofBitVec same).trans (call.code text i inside)

theorem Invocation.lower_executable {base : Addr} (call : Invocation base) (text : Text) :
    (lowerEntry call.cpu).mem.canExec (text.address base) (text.region base).bytes = true := by
  refine (canExec_cells_eq _ _ _ _ ?_).trans (call.executable text)
  intro i within
  have byteInText := caller_region_contains_offset _ (call.codeValid text) i within
  exact call.lower_unchanged _ (fun hit => call.stackCode text _ ⟨hit, byteInText⟩)

end Crypto.Ed25519.ScalarReduce.RISCV64
