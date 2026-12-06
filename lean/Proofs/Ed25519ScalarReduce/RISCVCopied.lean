import Proofs.Ed25519ScalarReduce.RISCVSnapshots

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute savedBase)

def savedRegion (s : CPU) : Region := ⟨savedBase s, 104⟩

theorem saved_slice (s : CPU) : savedRegion s = regionSlice (stackRegion s) 160 104 := by
  have base : savedBase s = (stackRegion s).base + 160#64 := by
    change s.reg 2 - 112#64 = s.reg 2 - 272#64 + 160#64
    bv_omega
  exact congrArg (fun p : Addr => (⟨p, 104⟩ : Region)) base

private theorem Invocation.input_cell {base : Addr} (call : Invocation base) (i j : Fin 8) :
    (inputRegion call.cpu).Contains (sourceAddress call.cpu i.val + BitVec.ofNat 64 j.val) := by
  rw [sourceAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ call.input.valid _ (by
    change 8 * i.val + j.val < 64
    have hi := i.isLt
    have hj := j.isLt
    omega)

theorem Invocation.copies_separate {base : Addr} (call : Invocation base) (i j : Fin 8) :
    64 ≤ ((sourceAddress (captured call.cpu) i.val + BitVec.ofNat 64 j.val) - (captured call.cpu).reg 2).toNat := by
  have view := call.captured_fields
  let p := sourceAddress call.cpu i.val + BitVec.ofNat 64 j.val
  have away : ¬ (localRegion call.cpu).Contains p :=
    fun hit => call.stackInput p ⟨call.locals_inside p hit, call.input_cell i j⟩
  have delta := caller_outside_delta _ call.locals_valid p away
  rw [sourceAddress, view.input, view.stack]
  exact (by decide : 64 ≤ 128).trans delta

private theorem Invocation.captured_input {base : Addr} (call : Invocation base) (i : Fin 8) :
    (captured call.cpu).mem.read64 (sourceAddress (captured call.cpu) i.val) =
      call.cpu.mem.read64 (sourceAddress call.cpu i.val) := by
  have view := call.captured_fields
  have same : sourceAddress (captured call.cpu) i.val = sourceAddress call.cpu i.val := by
    rw [sourceAddress, view.input]
    rfl
  rw [same, view.memory]
  apply read64_eq_of_cells
  intro j
  let p := sourceAddress call.cpu i.val + BitVec.ofNat 64 j.val
  have extent : (savedRegion call.cpu).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ 160 104 call.stack.valid (by change 264 ≤ 272; decide)
  have separate : ¬ (savedRegion call.cpu).Contains p := by
    rw [saved_slice]
    exact fun hit => call.stackInput p ⟨regionSlice_inside _ 160 104 call.stack.valid (by change 264 ≤ 272; decide) p hit, call.input_cell i j⟩
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ extent p separate)

theorem Invocation.snapshot_word {base : Addr} (call : Invocation base) (i : Fin 8) :
    (copied call.cpu).mem.read64 ((localRegion call.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      call.cpu.mem.read64 (sourceAddress call.cpu i.val) := by
  let s := captured call.cpu
  let baseAddr := (localRegion call.cpu).base
  change (execute (snapshots 8) s).mem.read64 (baseAddr + BitVec.ofNat 64 (8 * i.val)) = _
  rw [snapshots_memory s call.copies_separate, call.captured_fields.stack]
  exact (writeWords_word _ _ _ 8 i.val i.isLt (by decide)).trans (call.captured_input i)

theorem Invocation.snapshot_registers {base : Addr} (call : Invocation base) :
    (copied call.cpu).pc = base + 86#64 ∧
    (copied call.cpu).reg 2 = (localRegion call.cpu).base ∧
    (copied call.cpu).reg 8 = call.cpu.reg 11 ∧
    (copied call.cpu).reg 9 = (poolRegion base).base := by
  let s := captured call.cpu
  have view := call.captured_fields
  have pc : (copied call.cpu).pc = base + 86#64 := by
    change (execute (snapshots 8) s).pc = _
    rw [snapshots_cursor, show s.pc = base + 38#64 from view.pc]
    change base + 38#64 + 48#64 = base + 86#64
    bv_omega
  exact ⟨pc, (snapshots_keeps 8 s 2 (by decide)).trans view.stack,
    (snapshots_keeps 8 s 8 (by decide)).trans view.result, (snapshots_keeps 8 s 9 (by decide)).trans view.pool⟩

end Crypto.Ed25519.ScalarReduce.RISCV64
