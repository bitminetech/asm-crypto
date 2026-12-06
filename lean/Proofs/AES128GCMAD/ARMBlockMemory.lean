import Proofs.AES128GCMAD.ARMInitialize
import Proofs.AES128GCMAE.ARMInitialMemory

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_subset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.AES128CTR.ARM64 (encrypt4Schedule planeFrom subWordPlanes)
open Crypto.AES128GCMAE.ARM64 (Addr workspaceBase workspace_slot initialWrites blockArea hashArea counterArea
  emptyBlocks nonceMemory counterMemory write_width_frame)

theorem workspace_store_frame {base : Addr} (call : Invocation base) (lower len off : Nat) (width : MemWidth)
    (start : lower ≤ off) (fits : off + width.bytes ≤ lower + len) (work : lower + len ≤ 912) (p : Addr)
    (outside : ¬(⟨workspaceBase call.cpu + BitVec.ofNat 64 lower, len⟩ : Region).Contains p)
    (m : Arm64.Memory) (value : Addr) :
    (m.writeSized width (workspaceBase call.cpu + BitVec.ofNat 64 off) value).cells p = m.cells p := by
  apply write_width_frame
  rintro ⟨i, range, eq⟩
  have bound : off + width.bytes ≤ 912 := by omega
  have here : (⟨workspaceBase call.cpu + BitVec.ofNat 64 off, width.bytes⟩ : Region).Contains p := by
    rw [eq]
    exact caller_region_contains_offset _ (slot_valid call off width.bytes bound) _ range
  rw [workspace_slot _ _ _ (by omega)] at here
  apply outside
  rw [workspace_slot _ _ _ (by omega)]
  exact regionSlice_subset _ _ _ _ _ call.stackAccess.valid (by omega) (by omega)
    (by change 624 + lower + len ≤ 1536; omega) _ here

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2800000 in
theorem first_blocks_frame {base : Addr} (call : Invocation base) {entry s zeroed nonce counter out : State}
    (schedule : ScheduleReady call entry s) (blocks : BlocksReady call s zeroed nonce counter out)
    (p : Addr) (outside : ¬(initialWrites call.cpu).Contains p) : out.mem.cells p = s.mem.cells p := by
  have word (m : Arm64.Memory) (off : Nat) (value : Addr) (start : 704 ≤ off) (fits : off + 8 ≤ 816) :=
    workspace_store_frame call 704 112 off .X64 start fits (by decide) p outside m value
  have half (m : Arm64.Memory) (off : Nat) (value : Addr) (start : 704 ≤ off) (fits : off + 4 ≤ 816) :=
    workspace_store_frame call 704 112 off .W32 start fits (by decide) p outside m value
  have word64 (m : Arm64.Memory) (off : Nat) (value : Addr) (start : 704 ≤ off) (fits : off + 8 ≤ 816) :
      (m.write64 (workspaceBase call.cpu + BitVec.ofNat 64 off) value).cells p = m.cells p :=
    word m off value start fits
  simp only [blocks.finalMem, blocks.counterMem, blocks.nonceMem, blocks.zeroedMem,
    hashArea, counterMemory, counterArea, nonceMemory, emptyBlocks, blockArea,
    schedule.stack, blocks.counterStack, blocks.nonceStack, blocks.blockPointer, BitVec.add_assoc, BitVec.reduceAdd]
  rw [word64 _ 776 _ (by decide) (by decide), word64 _ 768 _ (by decide) (by decide),
    half _ 812 _ (by decide) (by decide), half _ 808 _ (by decide) (by decide), word _ 800 _ (by decide) (by decide),
    half _ 732 _ (by decide) (by decide), half _ 728 _ (by decide) (by decide), word _ 720 _ (by decide) (by decide),
    word _ 760 _ (by decide) (by decide), word _ 752 _ (by decide) (by decide),
    word _ 744 _ (by decide) (by decide), word _ 736 _ (by decide) (by decide),
    word _ 712 _ (by decide) (by decide), word _ 704 _ (by decide) (by decide)]

private theorem scale_round (round : Fin 11) : BitVec.ofNat 64 round.val <<< 6 = BitVec.ofNat 64 (64 * round.val) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm, BitVec.ofNat_mul]
  rfl

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2300000 in
theorem initialized_schedule {base : Addr} (call : Invocation base) {entry s zeroed nonce counter out : State}
    (schedule : ScheduleReady call entry s) (blocks : BlocksReady call s zeroed nonce counter out)
    (round : Fin 11) :
    encrypt4Schedule out round = subWordPlanes s (workspaceBase call.cpu + (BitVec.ofNat 64 round.val <<< 6)) := by
  funext word
  unfold encrypt4Schedule planeFrom subWordPlanes
  rw [blocks.schedule, scale_round]
  apply read64_eq_of_cells
  intro byte
  let i := 64 * round.val + 8 * word.val + byte.val
  let p := workspaceBase call.cpu + BitVec.ofNat 64 0 + BitVec.ofNat 64 i
  have fits : i < 704 := by dsimp [i]; have := round.isLt; have := word.isLt; have := byte.isLt; omega
  have keyByte : (⟨workspaceBase call.cpu + BitVec.ofNat 64 0, 704⟩ : Region).Contains p :=
    caller_region_contains_offset _ (slot_valid call 0 704 (by decide)) _ fits
  have outside : ¬(initialWrites call.cpu).Contains p := fun hit =>
    slot_disjoint call 0 704 704 112 (by decide) (by decide) p ⟨keyByte, hit⟩
  have preserved := first_blocks_frame call schedule blocks p outside
  simpa only [p, i, BitVec.ofNat_add, BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc] using preserved

end Crypto.AES128GCMAD.ARM64
