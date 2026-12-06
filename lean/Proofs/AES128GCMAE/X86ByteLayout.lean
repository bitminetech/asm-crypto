import Proofs.AES128GCMAE.X86InitialCipher
import Proofs.AES128GCMAE.ARMCounterLayout
import Proofs.X86_64.Memory64

namespace Crypto.AES128GCMAE.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read byteView_read32 byteView_read64 byteView_write32 byteView_write64)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.AES128CTR (blockInWords)
open Crypto.AES128CTR.X86_64 (encryptReadPlanes laneAddress)
open Crypto.Reference (GcmIv gcmJ0)
open EthLib.Cryptography.Aes (Block inc)

def blockAt (mem : Mem) (address : Val) : Block :=
  Vector.ofFn fun i : Fin 16 => UInt8.ofBitVec (mem.read (address + BitVec.ofNat 64 i.val))

theorem block_words (s : Cpu) (address : Val) (block : Fin 4) :
    blockInWords (encryptReadPlanes s address) block = blockAt s.mem (address + BitVec.ofNat 64 (16 * block.val)) := by
  apply Vector.ext
  intro i hi
  simp only [blockInWords, blockAt, Vector.getElem_ofFn, encryptReadPlanes, laneAddress]
  congr 1
  let byte := 16 * block.val + i
  let part : Fin 8 := ⟨byte % 8, Nat.mod_lt _ (by decide)⟩
  have words := read64_byte (byteView s.mem) (address + BitVec.ofNat 64 (8 * (byte / 8))) part
  rw [← byteView_read64, byteView_read, BitVec.add_assoc, ← BitVec.ofNat_add] at words
  have position : 8 * (byte / 8) + part.val = byte := by dsimp only [part]; omega
  rw [position] at words
  change (s.mem.readSize .q (address + BitVec.ofNat 64 (8 * (byte / 8)))).extractLsb' (8 * (byte % 8)) 8 = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact words

private theorem narrowed (word : Val) : Value.trunc .d word = (word.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Value.trunc, Size.mask, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp (config := {decide := true})

theorem byte_view_store_narrow (m : Mem) (p w : Val) :
    byteView (m.writeSize .d p (Value.trunc .d w)) = (byteView m).write32 p (w.setWidth 32) := by
  rw [narrowed, byteView_write32]

def storeNonce (m : Mem) (p first last : Val) (tail : BitVec 32) : Mem :=
  ((m.writeSize .q p first).writeSize .d (p + 8#64) (Value.trunc .d last)).writeSize .d (p + 12#64) (tail.setWidth 64)

theorem nonce_view (m : Mem) (p first last : Val) (tail : BitVec 32) :
    byteView (storeNonce m p first last tail) =
      (((byteView m).write64 p first).write32 (p + 8#64) (last.setWidth 32)).write32 (p + 12#64) tail := by
  rw [storeNonce, byteView_write32, byte_view_store_narrow, byteView_write64]

theorem block_from_iv (into source : Mem) (dest src : Val) (iv : GcmIv)
    (encoded : ∀ i : Fin 12, source.read (src + BitVec.ofNat 64 i.val) = iv[i].toBitVec) :
    blockAt (storeNonce into dest (source.readSize .q src) (source.readSize .d (src + 8#64)) 0x01000000#32) dest = gcmJ0 iv := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, Vector.getElem_ofFn]
  apply UInt8.toBitVec_inj.mp
  rw [UInt8.toBitVec_ofBitVec, ← byteView_read, nonce_view, byteView_read64, byteView_read32]
  exact (Crypto.AES128GCMAE.ARM64.stored_triplet_byte _ _ _ _ _ ⟨i, hi⟩).trans
    (Crypto.AES128GCMAE.ARM64.iv_words (byteView source) src iv encoded ⟨i, hi⟩)

theorem counter_from_iv (into source : Mem) (dest src : Val) (iv : GcmIv)
    (encoded : ∀ i : Fin 12, source.read (src + BitVec.ofNat 64 i.val) = iv[i].toBitVec) :
    blockAt (storeNonce into dest (source.readSize .q src) (source.readSize .d (src + 8#64)) 0x02000000#32) dest = inc 32 (gcmJ0 iv) := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, Vector.getElem_ofFn]
  apply UInt8.toBitVec_inj.mp
  rw [UInt8.toBitVec_ofBitVec, ← byteView_read, nonce_view, byteView_read64, byteView_read32]
  rw [← Crypto.AES128GCMAE.ARM64.initial_counter_reference]
  exact (Crypto.AES128GCMAE.ARM64.stored_triplet_byte _ _ _ _ _ ⟨i, hi⟩).trans
    (Crypto.AES128GCMAE.ARM64.counter_words (byteView source) src iv encoded ⟨i, hi⟩)

end Crypto.AES128GCMAE.X86_64
