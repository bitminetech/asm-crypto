import Proofs.AES128GCMAD.ARMBlockMemory
import Proofs.AES128GCMAE.ARMInitialCounter

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.AES128GCMAE.ARM64 (Addr workspaceBase callStack ivBuffer initialWrites blockAt blockArea hashArea counterArea
  emptyBlocks nonceMemory counterMemory ivHigh ivLow stored_triplet_byte stored_zero_byte iv_words counter_words
  initial_counter_reference)
open Crypto.Reference (gcmJ0)
open EthLib.Base.ByteOrder (toBE)
open EthLib.Cryptography.Aes (inc)

private theorem iv_in_zeroed {base : Addr} (call : Invocation base) {entry s zeroed nonce counter out : State}
    (ready : ReadyState call entry) (schedule : ScheduleReady call entry s)
    (blocks : BlocksReady call s zeroed nonce counter out)
    (i : Fin 12) : zeroed.mem.read8 (zeroed.readReg64 .x20 + BitVec.ofNat 64 i.val) = call.iv[i].toBitVec := by
  rw [blocks.ivPointer]
  let p := call.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val
  have inside : (ivBuffer call.cpu).Contains p := caller_region_contains_offset _ call.ivAccess.valid _ i.isLt
  have shared : call.scope.shared p := .inr (.inl inside)
  have noStack : ¬(callStack call.cpu).Contains p := fun hit => call.separate p (.inl hit) shared
  have offChild : ¬(stackRegion (workspaceBase call.cpu) 624).Contains p :=
    fun hit => noStack (child_inside call 624 (by decide) p hit)
  have offSchedule : ¬(⟨workspaceBase call.cpu, 704⟩ : Region).Contains p := fun hit =>
    noStack (slot_inside call 0 704 (by decide) p (by simpa only [BitVec.add_zero] using hit))
  have away : ¬(initialWrites call.cpu).Contains p := fun hit => noStack (slot_inside call 704 112 (by decide) p hit)
  have stored (m : Arm64.Memory) (off : Nat) (start : 704 ≤ off) (fits : off + 8 ≤ 816) :=
    workspace_store_frame call 704 112 off .X64 start fits (by decide) p away m 0#64
  have initial : zeroed.mem.cells p = s.mem.cells p := by
    simp only [blocks.zeroedMem, emptyBlocks, blockArea, schedule.stack, BitVec.add_assoc, BitVec.reduceAdd]
    rw [stored _ 760 (by decide) (by decide), stored _ 752 (by decide) (by decide),
      stored _ 744 (by decide) (by decide), stored _ 736 (by decide) (by decide),
      stored _ 712 (by decide) (by decide), stored _ 704 (by decide) (by decide)]
  have cells : zeroed.mem.cells p = call.cpu.mem.cells p := initial.trans
    ((schedule.frame p offChild offSchedule).trans ((congrArg (fun m : Arm64.Memory => m.cells p) ready.memory).trans
      (frame_keeps_shared call p shared)))
  exact (read8_of_cell p cells).trans (call.ivEncoding i)

set_option maxRecDepth 10000 in
theorem after_nonce_frame {base : Addr} (call : Invocation base) {s zeroed nonce counter out : State}
    (blocks : BlocksReady call s zeroed nonce counter out) (p : Addr)
    (outside : ¬(⟨workspaceBase call.cpu + BitVec.ofNat 64 768, 48⟩ : Region).Contains p) :
    out.mem.cells p = nonce.mem.cells p := by
  have word (m : Arm64.Memory) (off : Nat) (value : Addr) (start : 768 ≤ off) (fits : off + 8 ≤ 816) :=
    workspace_store_frame call 768 48 off .X64 start fits (by decide) p outside m value
  have half (m : Arm64.Memory) (off : Nat) (value : Addr) (start : 768 ≤ off) (fits : off + 4 ≤ 816) :=
    workspace_store_frame call 768 48 off .W32 start fits (by decide) p outside m value
  have word64 (m : Arm64.Memory) (off : Nat) (value : Addr) (start : 768 ≤ off) (fits : off + 8 ≤ 816) :
      (m.write64 (workspaceBase call.cpu + BitVec.ofNat 64 off) value).cells p = m.cells p := word m off value start fits
  simp only [blocks.finalMem, blocks.counterMem, hashArea, counterMemory, counterArea,
    blocks.counterStack, blocks.nonceStack, BitVec.add_assoc, BitVec.reduceAdd]
  rw [word64 _ 776 _ (by decide) (by decide), word64 _ 768 _ (by decide) (by decide),
    half _ 812 _ (by decide) (by decide), half _ 808 _ (by decide) (by decide), word _ 800 _ (by decide) (by decide)]

private theorem truncate_word (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by
  simp [BitVec.zeroExtend, BitVec.truncate]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem block_j0 {base : Addr} (call : Invocation base) {entry s zeroed nonce counter out : State}
    (ready : ReadyState call entry) (schedule : ScheduleReady call entry s)
    (blocks : BlocksReady call s zeroed nonce counter out) :
    blockAt out.mem (workspaceBase call.cpu + 720#64) = gcmJ0 call.iv := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, Vector.getElem_ofFn]
  apply UInt8.toBitVec_inj.mp
  let p := workspaceBase call.cpu + 720#64 + BitVec.ofNat 64 i
  have inJ0 : (⟨workspaceBase call.cpu + BitVec.ofNat 64 720, 16⟩ : Region).Contains p :=
    caller_region_contains_offset _ (slot_valid call 720 16 (by decide)) _ hi
  have away : ¬(⟨workspaceBase call.cpu + BitVec.ofNat 64 768, 48⟩ : Region).Contains p :=
    fun hit => slot_disjoint call 720 16 768 48 (by decide) (by decide) p ⟨inJ0, hit⟩
  change out.mem.read8 p = _
  rw [read8_of_cell p (after_nonce_frame call blocks p away)]
  let pointer := workspaceBase call.cpu + 720#64
  let first := zeroed.mem.read64 (zeroed.readReg64 .x20)
  let middle := zeroed.mem.read32 (zeroed.readReg64 .x20 + 8#64)
  have triplet : nonce.mem = ((zeroed.mem.write64 pointer first).write32 (pointer + 8#64) middle).write32 (pointer + 12#64) 0x01000000#32 := by
    rw [blocks.nonceMem]
    simp only [nonceMemory, blocks.blockPointer, Memory.writeSized, ivHigh, ivLow, truncate_word,
      pointer, first, middle, BitVec.add_assoc, BitVec.reduceAdd]
    rfl
  rw [triplet]
  have bytes := stored_triplet_byte zeroed.mem pointer first middle 0x01000000#32 ⟨i, hi⟩
  exact bytes.trans (iv_words zeroed.mem (zeroed.readReg64 .x20) call.iv (iv_in_zeroed call ready schedule blocks) ⟨i, hi⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem block_zero {base : Addr} (call : Invocation base) {entry s zeroed nonce counter out : State}
    (schedule : ScheduleReady call entry s) (blocks : BlocksReady call s zeroed nonce counter out) :
    blockAt out.mem (workspaceBase call.cpu + 704#64) = toBE 16 0 := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, Vector.getElem_ofFn, EthLib.Base.ByteOrder.getElem_toBE, Nat.zero_div, Nat.zero_mod]
  apply UInt8.toBitVec_inj.mp
  let p := workspaceBase call.cpu + 704#64 + BitVec.ofNat 64 i
  change out.mem.read8 p = 0#8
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
  simpa only [p, BitVec.add_assoc, BitVec.reduceAdd] using stored_zero_byte s.mem (workspaceBase call.cpu + 704#64) ⟨i, hi⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem data_counter_initialized {base : Addr} (call : Invocation base) {entry s zeroed nonce counter out : State}
    (ready : ReadyState call entry) (schedule : ScheduleReady call entry s)
    (blocks : BlocksReady call s zeroed nonce counter out) :
    blockAt out.mem (workspaceBase call.cpu + 800#64) = inc 32 (gcmJ0 call.iv) := by
  rw [← initial_counter_reference]
  apply Vector.ext
  intro i hi
  simp only [blockAt, Vector.getElem_ofFn]
  apply UInt8.toBitVec_inj.mp
  let pointer := workspaceBase call.cpu + 800#64
  let p := pointer + BitVec.ofNat 64 i
  change out.mem.read8 p = _
  have here : (⟨workspaceBase call.cpu + BitVec.ofNat 64 800, 16⟩ : Region).Contains p :=
    caller_region_contains_offset _ (slot_valid call 800 16 (by decide)) _ hi
  have away : ¬(⟨workspaceBase call.cpu + BitVec.ofNat 64 768, 16⟩ : Region).Contains p :=
    fun hit => slot_disjoint call 768 16 800 16 (by decide) (by decide) p ⟨hit, here⟩
  have store (m : Arm64.Memory) (atOffset : Nat) (first : 768 ≤ atOffset) (last : atOffset + 8 ≤ 784) :
      (m.write64 (workspaceBase call.cpu + BitVec.ofNat 64 atOffset) 0#64).cells p = m.cells p :=
    workspace_store_frame call 768 16 atOffset .X64 first last (by decide) p away m 0#64
  have preserved : out.mem.cells p = counter.mem.cells p := by
    simp only [blocks.finalMem, hashArea, blocks.counterStack, BitVec.add_assoc, BitVec.reduceAdd]
    rw [store _ 776 (by decide) (by decide), store _ 768 (by decide) (by decide)]
  rw [read8_of_cell p preserved]
  let first := zeroed.mem.read64 (zeroed.readReg64 .x20)
  let middle := zeroed.mem.read32 (zeroed.readReg64 .x20 + 8#64)
  have triplet : counter.mem = ((nonce.mem.write64 pointer first).write32 (pointer + 8#64) middle).write32 (pointer + 12#64) 0x02000000#32 := by
    simp only [blocks.counterMem, counterMemory, counterArea, blocks.nonceStack, blocks.nonceHigh, blocks.nonceLow,
      ivHigh, ivLow, Memory.writeSized, truncate_word, pointer, first, middle]
    rfl
  rw [triplet]
  have bytes := stored_triplet_byte nonce.mem pointer first middle 0x02000000#32 ⟨i, hi⟩
  exact bytes.trans (counter_words zeroed.mem (zeroed.readReg64 .x20) call.iv (iv_in_zeroed call ready schedule blocks) ⟨i, hi⟩)

end Crypto.AES128GCMAD.ARM64
