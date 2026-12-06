import Proofs.AES128GCMAE.ARMInitialize

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_subset)

def initialWrites (start : State) : Region := ⟨workspaceBase start + 704#64, 112⟩

theorem workspace_store_frame {base : Addr} (call : Invocation base) (lower len off : Nat) (width : MemWidth)
    (start : lower ≤ off) (fits : off + width.bytes ≤ lower + len) (workspace : lower + len ≤ 912) (p : Addr)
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

private theorem initialized_store_frame {base : Addr} (call : Invocation base) (off : Nat) (width : MemWidth)
    (start : 704 ≤ off) (fits : off + width.bytes ≤ 816) (p : Addr)
    (outside : ¬(initialWrites call.cpu).Contains p) (m : Arm64.Memory) (value : Addr) :
    (m.writeSized width (workspaceBase call.cpu + BitVec.ofNat 64 off) value).cells p = m.cells p :=
  workspace_store_frame call 704 112 off width start fits (by decide) p outside m value

set_option maxRecDepth 10000 in
theorem zero_blocks_frame {base : Addr} (call : Invocation base) {s : State} (stack : s.sp = workspaceBase call.cpu)
    (p : Addr) (outside : ¬(initialWrites call.cpu).Contains p) : (emptyBlocks s).cells p = s.mem.cells p := by
  have word (m : Arm64.Memory) (off : Nat) (value : Addr) (start : 704 ≤ off) (fits : off + 8 ≤ 816) :=
    initialized_store_frame call off .X64 start fits p outside m value
  simp only [emptyBlocks, blockArea, stack, BitVec.add_assoc, BitVec.reduceAdd]
  rw [word _ 760 _ (by decide) (by decide), word _ 752 _ (by decide) (by decide),
    word _ 744 _ (by decide) (by decide), word _ 736 _ (by decide) (by decide),
    word _ 712 _ (by decide) (by decide), word _ 704 _ (by decide) (by decide)]

set_option maxRecDepth 10000 in
theorem after_nonce_frame {base : Addr} (call : Invocation base) {s zeroed nonce counter out : State}
    (blocks : FirstBlocksReady call s zeroed nonce counter out) (p : Addr)
    (outside : ¬(⟨workspaceBase call.cpu + BitVec.ofNat 64 768, 48⟩ : Crypto.Baseline.Region).Contains p) :
    out.mem.cells p = nonce.mem.cells p := by
  have word (m : Arm64.Memory) (off : Nat) (value : Addr) (start : 768 ≤ off) (fits : off + 8 ≤ 816) :=
    workspace_store_frame call 768 48 off .X64 start fits (by decide) p outside m value
  have half (m : Arm64.Memory) (off : Nat) (value : Addr) (start : 768 ≤ off) (fits : off + 4 ≤ 816) :=
    workspace_store_frame call 768 48 off .W32 start fits (by decide) p outside m value
  have word64 (m : Arm64.Memory) (off : Nat) (value : Addr) (start : 768 ≤ off) (fits : off + 8 ≤ 816) :
      (m.write64 (workspaceBase call.cpu + BitVec.ofNat 64 off) value).cells p = m.cells p :=
    word m off value start fits
  simp only [blocks.finalMem, blocks.counterMem, hashArea, counterMemory, counterArea,
    blocks.counterStack, blocks.nonceStack, BitVec.add_assoc, BitVec.reduceAdd]
  rw [word64 _ 776 _ (by decide) (by decide), word64 _ 768 _ (by decide) (by decide),
    half _ 812 _ (by decide) (by decide), half _ 808 _ (by decide) (by decide), word _ 800 _ (by decide) (by decide)]

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2800000 in
theorem first_blocks_frame {base : Addr} (call : Invocation base) {entry s zeroed nonce counter out : State}
    (schedule : ScheduleReady call entry s) (blocks : FirstBlocksReady call s zeroed nonce counter out)
    (p : Addr) (outside : ¬(initialWrites call.cpu).Contains p) : out.mem.cells p = s.mem.cells p := by
  have word (m : Arm64.Memory) (off : Nat) (value : Addr) (start : 704 ≤ off) (fits : off + 8 ≤ 816) :=
    initialized_store_frame call off .X64 start fits p outside m value
  have half (m : Arm64.Memory) (off : Nat) (value : Addr) (start : 704 ≤ off) (fits : off + 4 ≤ 816) :=
    initialized_store_frame call off .W32 start fits p outside m value
  have word64 (m : Arm64.Memory) (off : Nat) (value : Addr) (start : 704 ≤ off) (fits : off + 8 ≤ 816) :
      (m.write64 (workspaceBase call.cpu + BitVec.ofNat 64 off) value).cells p = m.cells p :=
    word m off value start fits
  simp only [blocks.finalMem, blocks.counterMem, blocks.nonceMem, blocks.zeroedMem,
    hashArea, counterMemory, counterArea, nonceMemory, emptyBlocks, blockArea,
    schedule.stack, blocks.counterStack, blocks.nonceStack, blocks.blockPointer, BitVec.add_assoc, BitVec.reduceAdd]
  rw [word64 _ 776 _ (by decide) (by decide), word64 _ 768 _ (by decide) (by decide),
    half _ 812 _ (by decide) (by decide), half _ 808 _ (by decide) (by decide), word _ 800 _ (by decide) (by decide),
    half _ 732 _ (by decide) (by decide), half _ 728 _ (by decide) (by decide), word _ 720 _ (by decide) (by decide),
    word _ 760 _ (by decide) (by decide), word _ 752 _ (by decide) (by decide), word _ 744 _ (by decide) (by decide),
    word _ 736 _ (by decide) (by decide), word _ 712 _ (by decide) (by decide), word _ 704 _ (by decide) (by decide)]

end Crypto.AES128GCMAE.ARM64
