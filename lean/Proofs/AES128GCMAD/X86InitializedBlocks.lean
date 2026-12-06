import Proofs.AES128GCMAD.X86InitialMemory

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.AES128GCMAE.X86_64 (wrapperStack wrapperPC callStack workspace_address blockAt)
open Crypto.X86_64 (Event byteView byteView_read byteView_read64 MemoryEffect read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Reference (gcmJ0)
open EthLib.Cryptography.Aes (Block inc)

theorem block_at_congr (left right : Mem) (p : Val)
    (same : ∀ i < 16, left.read (p + BitVec.ofNat 64 i) = right.read (p + BitVec.ofNat 64 i)) :
    blockAt left p = blockAt right p := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, Vector.getElem_ofFn]
  rw [same i hi]

theorem write_outside_block {base : Val} (call : Invocation base) (off store : Nat)
    (size : Size) (m : Mem) (v : Val) (endBlock : off + 16 ≤ 824) (endWrite : store + size.bytes ≤ 824)
    (apart : off + 16 ≤ store ∨ store + size.bytes ≤ off) :
    blockAt (m.writeSize size (wrapperStack call.cpu + BitVec.ofNat 64 store) v) (wrapperStack call.cpu + BitVec.ofNat 64 off) =
      blockAt m (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  have disjoint : (workSlot (wrapperStack call.cpu) off 16).Disjoint (workSlot (wrapperStack call.cpu) store size.bytes) := by
    rcases apart with before | after
    · exact workspace_disjoint call _ _ _ _ before endWrite
    · exact fun p hit => workspace_disjoint call _ _ _ _ after endBlock p ⟨hit.2, hit.1⟩
  apply block_at_congr
  intro i fits
  have located := caller_region_contains_offset _ (workspace_region call off 16 endBlock).1 i fits
  exact workspace_store_keep call store size.bytes store size le_rfl le_rfl endWrite
    (fun hit => disjoint _ ⟨located, hit⟩) m v

theorem zero_words (m : Mem) (p : Val)
    (lo : m.readSize .q p = 0#64) (hi : m.readSize .q (p + 8#64) = 0#64) :
    blockAt m p = Vector.replicate 16 0 := by
  apply Vector.ext
  intro i h
  simp only [blockAt, Vector.getElem_ofFn, Vector.getElem_replicate]
  apply UInt8.toBitVec_inj.mp
  rw [UInt8.toBitVec_ofBitVec]
  by_cases low : i < 8
  · rw [← byteView_read, ← read64_byte (byteView m) p ⟨i, low⟩, ← byteView_read64, lo]
    simp
  · let j : Fin 8 := ⟨i - 8, by omega⟩
    have index : 8 + j.val = i := by dsimp [j]; omega
    have q := read64_byte (byteView m) (p + 8#64) j
    rw [← byteView_read64, hi, byteView_read, BitVec.add_assoc,
      ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add, index] at q
    simpa using q.symm

theorem zero_block_stores {base : Val} (call : Invocation base) (m : Mem) (off : Nat) (fits : off + 16 ≤ 824) :
    let p := wrapperStack call.cpu + BitVec.ofNat 64 off
    blockAt ((m.writeSize .q p 0#64).writeSize .q (p + 8#64) 0#64) p = Vector.replicate 16 0 := by
  let p := wrapperStack call.cpu + BitVec.ofNat 64 off
  let first := m.writeSize .q p 0#64
  apply zero_words
  · have second : p + 8#64 = wrapperStack call.cpu + BitVec.ofNat 64 (off + 8) := by rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [second]
    apply Eq.trans _ (read64_write64 m p 0#64)
    apply Mem.readN_congr _ _ _ 8
    intro i hi
    have here := caller_region_contains_offset _ (workspace_region call off 8 (by omega)).1 i hi
    exact workspace_store_keep call (off + 8) 8 (off + 8) .q le_rfl (by rfl) (by omega)
      (fun hit => workspace_disjoint call off 8 (off + 8) 8 (by omega) fits _ ⟨here, hit⟩) first 0#64
  · exact read64_write64 first (p + 8#64) 0#64

theorem block_link_keep {base : Val} (call : Invocation base) (m : Mem) (off : Nat) (fits : off + 16 ≤ 824) (v : Val) :
    blockAt (m.writeSize .q (wrapperStack call.cpu - 8#64) v) (wrapperStack call.cpu + BitVec.ofNat 64 off) =
      blockAt m (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  apply block_at_congr
  intro i hi
  apply MemoryEffect.frame (MemoryEffect.write .q _ v)
  rintro ⟨j, finite, same⟩
  have located := caller_region_contains_offset _ (workspace_region call off 16 fits).1 i hi
  have saved : wrapperStack call.cpu - 8#64 = (callStack call.cpu).base + 656#64 := by
    rw [workspace_address, show 664#64 = 656#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have occupied : (regionSlice (callStack call.cpu) 656 8).Contains
      (wrapperStack call.cpu + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    rw [same, saved]
    exact caller_region_contains_offset _ (stack_slot call 656 8 (by decide)).1 j finite
  change (workSlot (wrapperStack call.cpu) off 16).Contains _ at located
  rw [workspace_slot_eq] at located
  exact regionSlices_disjoint (callStack call.cpu) 656 8 (664 + off) 16 call.stackAccess.valid (by omega)
    (by change 664 + off + 16 ≤ 1536; omega) _ ⟨occupied, located⟩

end Crypto.AES128GCMAD.X86_64
