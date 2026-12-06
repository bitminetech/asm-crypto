import Proofs.AES128GCMAE.ARMInitialCounter
import Proofs.AES128GCMAE.ARMCipherCall

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.AES128CTR (blockInPlanes)
open Crypto.AES128CTR.ARM64 (planeFrom encrypt4Schedule)
open Crypto.Reference (gcmJ0 aes128Expand)
open EthLib.Base.ByteOrder (toBE)
open EthLib.Cryptography.Aes (cipher inc roundKey)

structure FirstMaterial {base : Addr} (call : Invocation base) (out : State) : Prop where
  hashKey : blockAt out.mem (workspaceBase call.cpu + 704#64) = cipher 10 (aes128Expand call.key) (toBE 16 0)
  tagMask : blockAt out.mem (workspaceBase call.cpu + 720#64) = cipher 10 (aes128Expand call.key) (gcmJ0 call.iv)
  nextCounter : blockAt out.mem (workspaceBase call.cpu + 800#64) = inc 32 (gcmJ0 call.iv)
  roundKeys : ∀ (round : Fin 11) (block : Fin 4),
    blockInPlanes (planeFrom out (workspaceBase call.cpu + BitVec.ofNat 64 (64 * round.val))) block =
      roundKey (Nr := 10) (aes128Expand call.key) round.val (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2900000 in
theorem first_cipher_material {base : Addr} (call : Invocation base) {entry s zeroed nonce counter ready out : State}
    {events : List InstructionObservation} (start : LinkedExecution (imageAt base) call.cpu events s)
    (schedule : ScheduleReady call entry s) (blocks : FirstBlocksReady call s zeroed nonce counter ready)
    (encrypted : InitialCipher call ready out) : FirstMaterial call out := by
  have nonce0 := block_zero call schedule blocks
  have nonce1 := block_j0 call start schedule blocks
  have initial := data_counter_initialized call start schedule blocks
  have first := encrypted.encrypted 0
  have second := encrypted.encrypted 1
  rw [block_words_at, block_words_at] at first second
  simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, BitVec.add_zero,
    BitVec.add_assoc, BitVec.reduceAdd] at first second
  have k0 : blockAt out.mem (workspaceBase call.cpu + 704#64) = cipher 10 (aes128Expand call.key) (toBE 16 0) :=
    first.trans (congrArg (cipher 10 (aes128Expand call.key)) nonce0)
  have k1 : blockAt out.mem (workspaceBase call.cpu + 720#64) = cipher 10 (aes128Expand call.key) (gcmJ0 call.iv) :=
    second.trans (congrArg (cipher 10 (aes128Expand call.key)) nonce1)
  have counterCells : blockAt out.mem (workspaceBase call.cpu + 800#64) = blockAt ready.mem (workspaceBase call.cpu + 800#64) := by
    apply Vector.ext
    intro i bound
    simp only [blockAt, Vector.getElem_ofFn]
    congr 1
    let p := workspaceBase call.cpu + 800#64 + BitVec.ofNat 64 i
    have hit : (⟨workspaceBase call.cpu + BitVec.ofNat 64 800, 16⟩ : Region).Contains p :=
      caller_region_contains_offset _ (slot_valid call 800 16 (by decide)) _ bound
    have offStack h := child_slot_disjoint call 384 800 16 (by decide) (by decide) p ⟨h, hit⟩
    have offData h := slot_disjoint call 704 64 800 16 (by decide) (by decide) p ⟨h, hit⟩
    exact read8_of_cell p (encrypted.frame p offStack offData)
  refine ⟨k0, k1, counterCells.trans initial, ?_⟩
  intro round block
  have identical : planeFrom out (workspaceBase call.cpu + BitVec.ofNat 64 (64 * round.val)) = encrypt4Schedule ready round := by
    funext word
    simp only [encrypt4Schedule, planeFrom, blocks.schedule]
    apply read64_eq_of_cells
    intro byte
    let offset := 64 * round.val + 8 * word.val + byte.val
    let p := workspaceBase call.cpu + BitVec.ofNat 64 0 + BitVec.ofNat 64 offset
    have bounded : offset < 704 := by have := round.isLt; have := word.isLt; have := byte.isLt; dsimp [offset]; omega
    have hit : (⟨workspaceBase call.cpu + BitVec.ofNat 64 0, 704⟩ : Region).Contains p :=
      caller_region_contains_offset _ (slot_valid call 0 704 (by decide)) _ bounded
    have offStack h := child_slot_disjoint call 384 0 704 (by decide) (by decide) p ⟨h, hit⟩
    have offData h := slot_disjoint call 0 704 704 64 (by decide) (by decide) p ⟨hit, h⟩
    simpa only [p, offset, BitVec.ofNat_add, BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc] using encrypted.frame p offStack offData
  rw [identical, initialized_schedule call schedule blocks]
  exact schedule.roundKeys round block

set_option maxRecDepth 10000 in
theorem first_cipher_accumulator {base : Addr} (call : Invocation base) {s zeroed nonce counter ready out : State}
    (blocks : FirstBlocksReady call s zeroed nonce counter ready) (encrypted : InitialCipher call ready out) :
    blockAt out.mem (workspaceBase call.cpu + 768#64) = toBE 16 0 := by
  apply Vector.ext
  intro i bound
  simp only [blockAt, Vector.getElem_ofFn, EthLib.Base.ByteOrder.getElem_toBE, Nat.zero_div, Nat.zero_mod]
  apply UInt8.toBitVec_inj.mp
  let p := workspaceBase call.cpu + 768#64 + BitVec.ofNat 64 i
  change out.mem.read8 p = 0#8
  have hit : (⟨workspaceBase call.cpu + BitVec.ofNat 64 768, 16⟩ : Region).Contains p :=
    caller_region_contains_offset _ (slot_valid call 768 16 (by decide)) _ bound
  have offStack h := child_slot_disjoint call 384 768 16 (by decide) (by decide) p ⟨h, hit⟩
  have offData h := slot_disjoint call 704 64 768 16 (by decide) (by decide) p ⟨h, hit⟩
  rw [read8_of_cell p (encrypted.frame p offStack offData), blocks.finalMem, hashArea, blocks.counterStack]
  exact stored_zero_byte counter.mem (workspaceBase call.cpu + 768#64) ⟨i, bound⟩


end Crypto.AES128GCMAE.ARM64
