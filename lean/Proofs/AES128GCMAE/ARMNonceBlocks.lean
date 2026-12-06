import Proofs.AES128GCMAE.ARMCounterLayout

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset read8_of_cell read8_write8)
open Crypto.Reference (gcmJ0)
open EthLib.Base.ByteOrder (toBE)

theorem iv_in_zeroed {base : Addr} (call : Invocation base) {entry s zeroed nonce counter out : State}
    {events : List InstructionObservation} (start : LinkedExecution (imageAt base) call.cpu events s)
    (schedule : ScheduleReady call entry s) (blocks : FirstBlocksReady call s zeroed nonce counter out)
    (i : Fin 12) : zeroed.mem.read8 (zeroed.readReg64 .x20 + BitVec.ofNat 64 i.val) = call.iv[i].toBitVec := by
  rw [blocks.ivPointer]
  let p := call.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val
  have inside : (ivBuffer call.cpu).Contains p := caller_region_contains_offset _ call.ivAccess.valid _ i.isLt
  have noStack : ¬(callStack call.cpu).Contains p := fun hit => call.separate p (.inl hit) (.inr (.inl inside))
  have outside : ¬(initialWrites call.cpu).Contains p := fun hit =>
    noStack (slot_inside call 704 112 (by decide) p hit)
  have initial : s.mem.cells p = call.cpu.mem.cells p := shared_frame call start p (.inr (.inl inside))
  exact (read8_of_cell p ((congrArg (fun m : Arm64.Memory => m.cells p) blocks.zeroedMem).trans
    ((zero_blocks_frame call schedule.stack p outside).trans initial))).trans (call.ivEncoding i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6200000 in
theorem block_j0 {base : Addr} (call : Invocation base) {entry s zeroed nonce counter out : State}
    {events : List InstructionObservation} (start : LinkedExecution (imageAt base) call.cpu events s)
    (schedule : ScheduleReady call entry s) (blocks : FirstBlocksReady call s zeroed nonce counter out) :
    blockAt out.mem (workspaceBase call.cpu + 720#64) = gcmJ0 call.iv := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, Vector.getElem_ofFn]
  apply UInt8.toBitVec_inj.mp
  change out.mem.read8 (workspaceBase call.cpu + 720#64 + BitVec.ofNat 64 i) = (gcmJ0 call.iv)[i].toBitVec
  let p := workspaceBase call.cpu + 720#64 + BitVec.ofNat 64 i
  have inJ0 : (⟨workspaceBase call.cpu + BitVec.ofNat 64 720, 16⟩ : Region).Contains p :=
    caller_region_contains_offset _ (slot_valid call 720 16 (by decide)) _ hi
  have away : ¬(⟨workspaceBase call.cpu + BitVec.ofNat 64 768, 48⟩ : Region).Contains p :=
    fun hit => slot_disjoint call 720 16 768 48 (by decide) (by decide) p ⟨inJ0, hit⟩
  change out.mem.read8 p = _
  have read : out.mem.read8 p = nonce.mem.read8 p := read8_of_cell p (after_nonce_frame call blocks p away)
  rw [read]
  let pointer := workspaceBase call.cpu + 720#64
  let first := zeroed.mem.read64 (zeroed.readReg64 .x20)
  let middle := zeroed.mem.read32 (zeroed.readReg64 .x20 + 8#64)
  have width (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by
    simp [BitVec.zeroExtend, BitVec.truncate]
  have triplet : nonce.mem = ((zeroed.mem.write64 pointer first).write32 (pointer + 8#64) middle).write32 (pointer + 12#64) 0x01000000#32 := by
    rw [blocks.nonceMem]
    simp only [nonceMemory, blocks.blockPointer, Memory.writeSized, ivHigh, ivLow, width,
      pointer, first, middle, BitVec.add_assoc, BitVec.reduceAdd]
    rfl
  rw [triplet]
  have bytes := stored_triplet_byte zeroed.mem pointer first middle 0x01000000#32 ⟨i, hi⟩
  have reference := iv_words zeroed.mem (zeroed.readReg64 .x20) call.iv (iv_in_zeroed call start schedule blocks) ⟨i, hi⟩
  exact bytes.trans reference

theorem stored_zero_byte (m : Arm64.Memory) (p : Addr) (i : Fin 16) :
    ((m.write64 p 0#64).write64 (p + 8#64) 0#64).read8 (p + BitVec.ofNat 64 i.val) = 0#8 := by
  fin_cases i <;>
    simp (config := {decide := true}) [Memory.write64, read8_write8, BitVec.add_assoc, BitVec.reduceAdd]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6200000 in
theorem block_zero {base : Addr} (call : Invocation base) {entry s zeroed nonce counter out : State}
    (schedule : ScheduleReady call entry s) (blocks : FirstBlocksReady call s zeroed nonce counter out) :
    blockAt out.mem (workspaceBase call.cpu + 704#64) = toBE 16 0 := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, Vector.getElem_ofFn, EthLib.Base.ByteOrder.getElem_toBE, Nat.zero_div, Nat.zero_mod]
  apply UInt8.toBitVec_inj.mp
  change out.mem.read8 (workspaceBase call.cpu + 704#64 + BitVec.ofNat 64 i) = 0#8
  let p := workspaceBase call.cpu + 704#64 + BitVec.ofNat 64 i
  have here : (⟨workspaceBase call.cpu + BitVec.ofNat 64 704, 16⟩ : Region).Contains p :=
    caller_region_contains_offset _ (slot_valid call 704 16 (by decide)) _ hi
  have apart (lower len : Nat) (ordered : 720 ≤ lower) (fits : lower + len ≤ 912) :
      ¬(⟨workspaceBase call.cpu + BitVec.ofNat 64 lower, len⟩ : Region).Contains p :=
    fun hit => slot_disjoint call 704 16 lower len ordered fits p ⟨here, hit⟩
  rw [read8_of_cell p (after_nonce_frame call blocks p (apart 768 48 (by decide) (by decide)))]
  have preserve (m : Arm64.Memory) (off : Nat) (width : MemWidth) (value : Addr)
      (ordered : 720 ≤ off) (fits : off + width.bytes ≤ 768) :=
    workspace_store_frame call 720 48 off width ordered fits (by decide) p (apart 720 48 (by decide) (by decide)) m value
  simp only [blocks.nonceMem, blocks.zeroedMem, nonceMemory, emptyBlocks, blockArea, schedule.stack,
    blocks.blockPointer, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [Memory.read8, preserve _ 732 .W32 _ (by decide) (by decide),
    preserve _ 728 .W32 _ (by decide) (by decide), preserve _ 720 .X64 _ (by decide) (by decide),
    preserve _ 760 .X64 _ (by decide) (by decide), preserve _ 752 .X64 _ (by decide) (by decide),
    preserve _ 744 .X64 _ (by decide) (by decide), preserve _ 736 .X64 _ (by decide) (by decide)]
  change ((s.mem.write64 (workspaceBase call.cpu + 704#64) 0#64).write64
    (workspaceBase call.cpu + 712#64) 0#64).read8 p = 0#8
  simpa only [p, BitVec.add_assoc, BitVec.reduceAdd] using
    stored_zero_byte s.mem (workspaceBase call.cpu + 704#64) ⟨i, hi⟩

end Crypto.AES128GCMAE.ARM64
