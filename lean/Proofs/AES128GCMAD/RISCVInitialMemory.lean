import Proofs.AES128GCMAD.RISCVInitialCode
import Proofs.AES128GCMAD.RISCVPathResources
import Proofs.AES128GCMAE.ARMFrame

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperStack wrapperSavedMemory)
open Crypto.Baseline
open Arm64 (MemWidth)
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Reference (GcmIv gcmJ0)
open EthLib.Cryptography.Aes (Block inc)

def workSlot (s : CPU) (off width : Nat) : Region := ⟨wrapperStack s + BitVec.ofNat 64 off, width⟩

theorem work_slot_position (s : CPU) (off width : Nat) :
    workSlot s off width = regionSlice (callStack s) (672 + off) width := by
  simp only [workSlot, workspace_address, regionSlice, BitVec.add_assoc, BitVec.ofNat_add]

theorem work_slot_geometry {base : Addr} (call : Invocation base) (off width : Nat) (fit : off + width ≤ 928) :
    (workSlot call.cpu off width).Valid ∧ ∀ p, (workSlot call.cpu off width).Contains p → (callStack call.cpu).Contains p := by
  rw [work_slot_position]
  exact stack_slot call (672 + off) width (by omega)

theorem workspace_store_keep {base : Addr} (call : Invocation base) (lower span off : Nat) (width : MemWidth)
    (started : lower ≤ off) (ending : off + width.bytes ≤ lower + span) (fit : lower + span ≤ 928)
    (m : Arm64.Memory) (v p : Addr) (outside : ¬(workSlot call.cpu lower span).Contains p) :
    (m.writeSized width (wrapperStack call.cpu + BitVec.ofNat 64 off) v).cells p = m.cells p := by
  apply Crypto.AES128GCMAE.ARM64.write_width_frame
  rintro ⟨i, hi, whereAt⟩
  have inside : (workSlot call.cpu off width.bytes).Contains p := by
    rw [whereAt]
    exact caller_region_contains_offset _ (work_slot_geometry call off width.bytes (by omega)).1 i hi
  apply outside
  rw [work_slot_position] at inside ⊢
  exact regionSlice_subset _ (672 + off) width.bytes (672 + lower) span call.stackAccess.valid
    (by omega) (by omega) (by change 672 + lower + span ≤ 1600; omega) _ inside

theorem workspace_disjoint {base : Addr} (call : Invocation base) (off n next m : Nat)
    (ordered : off + n ≤ next) (fit : next + m ≤ 928) :
    (workSlot call.cpu off n).Disjoint (workSlot call.cpu next m) := by
  rw [work_slot_position, work_slot_position]
  apply regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid (by omega)
  change 672 + next + m ≤ 1600
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3200000 in
theorem cleared_memory_frame {base : Addr} (call : Invocation base) {s : CPU}
    (stack : s.reg 2#5 = wrapperStack call.cpu) (p : Addr) (outside : ¬(workSlot call.cpu 704 64).Contains p) :
    (clearedMem s).cells p = s.mem.cells p := by
  unfold clearedMem
  rw [stack]
  generalize s.mem = original
  have fold (indices : List Nat) (m : Arm64.Memory) (all : ∀ i ∈ indices, i < 8) :
      (indices.foldl (fun state i => state.write64 (wrapperStack call.cpu + BitVec.ofNat 64 (704 + 8 * i)) 0) m).cells p =
        m.cells p := by
    induction indices generalizing m with
    | nil => rfl
    | cons i rest ih =>
      have last := all i List.mem_cons_self
      exact (ih _ (fun j hj => all j (List.mem_cons_of_mem _ hj))).trans
        (workspace_store_keep call 704 64 (704 + 8 * i) .X64 (by omega)
          (by change 704 + 8 * i + 8 ≤ 768; omega) (by decide) m 0 p outside)
  exact fold _ original (fun i hi => List.mem_range.mp hi)

set_option maxRecDepth 10500 in
theorem initial_memory_frame {base : Addr} (call : Invocation base) {s : CPU}
    (stack : s.reg 2#5 = wrapperStack call.cpu) (p : Addr) (outside : ¬(workSlot call.cpu 704 112).Contains p) :
    (initialMemory s).cells p = s.mem.cells p := by
  have keep64 (m : Arm64.Memory) (off : Nat) (v : Addr) (lo : 704 ≤ off) (hi : off + 8 ≤ 816) :
      (m.write64 (wrapperStack call.cpu + BitVec.ofNat 64 off) v).cells p = m.cells p :=
    workspace_store_keep call 704 112 off .X64 lo hi (by decide) m v p outside
  have keep32 (m : Arm64.Memory) (off : Nat) (v : BitVec 32) (lo : 704 ≤ off) (hi : off + 4 ≤ 816) :
      (m.write32 (wrapperStack call.cpu + BitVec.ofNat 64 off) v).cells p = m.cells p := by
    simpa only [Arm64.Memory.writeSized, BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq] using
      workspace_store_keep call 704 112 off .W32 lo hi (by decide) m (v.zeroExtend 64) p outside
  have noClear : ¬(workSlot call.cpu 704 64).Contains p := by
    rw [work_slot_position] at outside ⊢
    exact fun inside => outside (regionSlice_subset _ 1376 64 1376 112 call.stackAccess.valid (by decide) (by decide)
      (by change 1376 + 112 ≤ 1600; decide) p inside)
  simp only [initialMemory, storeIv, stack, BitVec.add_assoc, BitVec.reduceAdd]
  rw [keep64 _ 776 _ (by decide) (by decide), keep64 _ 768 _ (by decide) (by decide),
    keep32 _ 812 _ (by decide) (by decide), keep32 _ 808 _ (by decide) (by decide), keep64 _ 800 _ (by decide) (by decide),
    keep32 _ 732 _ (by decide) (by decide), keep32 _ 728 _ (by decide) (by decide), keep64 _ 720 _ (by decide) (by decide)]
  exact cleared_memory_frame call stack p noClear

end Crypto.AES128GCMAD.RISCV64
