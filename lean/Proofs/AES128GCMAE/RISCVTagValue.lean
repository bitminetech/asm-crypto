import Proofs.AES128GCMAE.RISCVOutputMemory
import Proofs.AES128CTR.CounterEncoding

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.AES128CTR (readBigEndianWord_byte)
open Crypto.AES128GCMAE.ARM64 (blockAt)
open Crypto.Reference (aes128Expand gcmBlockValue gcmTag gcmCiphertext_size)
open EthLib.Cryptography.Aes (Block)
open EthLib.Base.ByteOrder (ofBE ofBE_lt toBE toBE_ofBE ofBE_toBE_of_lt)
open AES128GHASH (Limbs)
open AES128GHASH.RV64 (fullWords octets)

private theorem octets_of_word (m : Arm64.Memory) (p : Addr) :
    (toBE 8 (Arm64.rev64 (m.read64 p)).toNat).toList = octets m p 8 := by
  apply List.ext_getElem
  · simp [octets]
  · intro i a b
    have fit : i < 8 := by simpa using a
    simpa only [Vector.getElem_toList, octets, List.getElem_map, List.getElem_range] using
      readBigEndianWord_byte m p ⟨i, fit⟩

private theorem big_word (m : Arm64.Memory) (p : Addr) :
    BitVec.ofNat 64 (ofBE (octets m p 8)) = Arm64.rev64 (m.read64 p) := by
  rw [← octets_of_word, ofBE_toBE_of_lt]
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact (Arm64.rev64 (m.read64 p)).isLt

theorem full_words_read64 (m : Arm64.Memory) (p : Addr) :
    (fullWords m p).pack = Arm64.rev64 (m.read64 p) ++ Arm64.rev64 (m.read64 (p + 8#64)) := by
  simp only [fullWords, Limbs.pack, big_word]

private theorem rev_xor (a b : Addr) : Arm64.rev64 (a ^^^ b) = Arm64.rev64 a ^^^ Arm64.rev64 b := by
  simp only [Arm64.rev64, BitVec.extractLsb'_xor, ← BitVec.xor_append]

private theorem stored_tag_words {base : Addr} (call : Invocation base) (s : CPU) :
    (writeTag call s).read64 (tagRegion call).base = tagLow s ∧
      (writeTag call s).read64 ((tagRegion call).base + 8#64) = tagHigh s := by
  let word (i : Nat) : Addr := if i = 0 then tagLow s else tagHigh s
  let p := (tagRegion call).base
  have memory : writeTag call s = writeWords s.mem p word 2 := by
    simp only [writeTag, writeWords, word, Nat.reduceMul, BitVec.add_zero, if_true, Nat.one_ne_zero, if_false]
    rfl
  rw [memory]
  refine ⟨?_, writeWords_word s.mem p word 2 1 (by decide) (by decide)⟩
  simpa only [word, if_true, Nat.reduceMul, BitVec.add_zero] using writeWords_word s.mem p word 2 0 (by decide) (by decide)

theorem tag_words_xor {base : Addr} (call : Invocation base) (s : CPU) :
    gcmBlockValue (blockAt (writeTag call s) (tagRegion call).base) =
      (fullWords s.mem (s.reg 2#5 + 768#64)).pack ^^^ gcmBlockValue (blockAt s.mem (s.reg 2#5 + 720#64)) := by
  rw [← full_words_value, ← full_words_value, full_words_read64, full_words_read64, full_words_read64]
  obtain ⟨lo, hi⟩ := stored_tag_words call s
  simp only [lo, hi, tagLow, tagHigh, rev_xor, BitVec.add_assoc, BitVec.reduceAdd]
  exact BitVec.xor_append.symm

private theorem block_decode (value : Block) : toBE 16 (gcmBlockValue value).toNat = value := by
  have fit : ofBE value.toList < 2 ^ 128 := by simpa only [Vector.length_toList] using ofBE_lt value.toList
  rw [gcmBlockValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, toBE_ofBE]

theorem tag_value {base : Addr} (call : Invocation base) {s : CPU} (state : HashState call s (authenticationValue call)) :
    blockAt (writeTag call s) (tagRegion call).base =
      gcmTag (aes128Expand call.key) call.iv call.associated.bytes (referenceCiphertext call) := by
  rw [← block_decode (blockAt (writeTag call s) (tagRegion call).base), tag_words_xor, state.stack, state.mask]
  have auth := state.accum
  change (fullWords s.mem (wrapperStack call.cpu + 768#64)).pack = _ at auth
  rw [auth]
  simp only [gcmTag, authenticationValue, ciphertextValue, aadValue, hashKey, referenceCiphertext, gcmCiphertext_size]

end Crypto.AES128GCMAE.RISCV64
