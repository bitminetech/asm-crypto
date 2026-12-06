import Proofs.AES128GCMAE.ARMNonceBlocks

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset read8_of_cell)
open Crypto.Reference (gcmJ0)
open EthLib.Cryptography.Aes (inc)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem data_counter_initialized {base : Addr} (call : Invocation base) {entry s zeroed nonce counter out : State}
    {events : List InstructionObservation} (start : LinkedExecution (imageAt base) call.cpu events s)
    (schedule : ScheduleReady call entry s) (blocks : FirstBlocksReady call s zeroed nonce counter out) :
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
  have width (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by simp [BitVec.zeroExtend, BitVec.truncate]
  have triplet : counter.mem = ((nonce.mem.write64 pointer first).write32 (pointer + 8#64) middle).write32 (pointer + 12#64) 0x02000000#32 := by
    simp only [blocks.counterMem, counterMemory, counterArea, blocks.nonceStack, blocks.nonceHigh, blocks.nonceLow,
      ivHigh, ivLow, Memory.writeSized, width, pointer, first, middle]
    rfl
  rw [triplet]
  have bytes := stored_triplet_byte nonce.mem pointer first middle 0x02000000#32 ⟨i, hi⟩
  have ref := counter_words zeroed.mem (zeroed.readReg64 .x20) call.iv (iv_in_zeroed call start schedule blocks) ⟨i, hi⟩
  exact bytes.trans ref

end Crypto.AES128GCMAE.ARM64
