import Proofs.AES128GCMAE.X86WritebackReplay
import Proofs.AES128GCMAE.X86HashCompose

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 MemoryEffect)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open AES128GHASH.X86_64 (limbsAt reverseWord)
open Crypto.Reference (gcmBlockValue gcmTag gcmCiphertext_size gcmRequired aes128Expand)
open EthLib.Base.ByteOrder (ofBE ofBE_lt toBE toBE_ofBE)
open EthLib.Cryptography.Aes (Block)

private theorem rev_xor (a b : Val) : Arm64.rev64 (a ^^^ b) = Arm64.rev64 a ^^^ Arm64.rev64 b := by
  simp only [Arm64.rev64, BitVec.extractLsb'_xor, ← BitVec.xor_append]

private theorem block_decode (data : Block) : toBE 16 (gcmBlockValue data).toNat = data := by
  have fit : ofBE data.toList < 2 ^ 128 := by simpa only [Vector.length_toList] using ofBE_lt data.toList
  rw [gcmBlockValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, toBE_ofBE]

private theorem tag_store_words (s : Cpu) :
    (writeTag s).readSize .q (tagAddress s) = tagLow s ∧
    (writeTag s).readSize .q (tagAddress s + 8#64) = tagHigh s := by
  let word (i : Nat) : Val := if i = 0 then tagLow s else tagHigh s
  let p := tagAddress s
  let m := byteView s.mem
  have encoded : byteView (writeTag s) = writeWords m p word 2 := by
    rw [writeTag, byteView_write64, byteView_write64]
    simp only [byteView, writeWords, word, Nat.reduceMul, BitVec.add_zero, if_true, Nat.one_ne_zero, if_false]
    rfl
  have lo := writeWords_word m p word 2 0 (by decide) (by decide)
  have hi := writeWords_word m p word 2 1 (by decide) (by decide)
  rw [byteView_read64, byteView_read64, encoded]
  refine ⟨?_, hi⟩
  simpa only [word, if_true, Nat.reduceMul, BitVec.add_zero] using lo

theorem tag_words_xor (s : Cpu) :
    gcmBlockValue (blockAt (writeTag s) (tagAddress s)) =
      gcmBlockValue (blockAt s.mem (s.regs.get .rsp + 768#64)) ^^^
        gcmBlockValue (blockAt s.mem (s.regs.get .rsp + 720#64)) := by
  rw [← limbs_block_value, ← limbs_block_value, ← limbs_block_value]
  obtain ⟨lo, hi⟩ := tag_store_words s
  simp only [limbsAt, AES128GHASH.Limbs.pack, lo, hi, tagLow, tagHigh, reverseWord, rev_xor,
    BitVec.add_assoc, BitVec.reduceAdd]
  exact BitVec.xor_append.symm

theorem tag_value {base : Val} (call : Invocation base) {s : Cpu} (hash : HashState call s (authenticationValue call)) :
    blockAt (writeTag s) (tagRegion call).base =
      gcmTag (aes128Expand call.key) call.iv call.associated.bytes (referenceCiphertext call) := by
  rw [← tag_position call hash.work, ← block_decode (blockAt (writeTag s) (tagAddress s)), tag_words_xor, hash.stack]
  have acc := hash.accum
  unfold accumulator at acc
  rw [acc, hash.mask]
  simp only [gcmTag, authenticationValue, textValue, aadValue, hashKey, referenceCiphertext, gcmCiphertext_size]

theorem output_size {base : Val} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    24 + call.plaintext.bytes.size + 16 ≤ call.outputExtent := room.trans call.capacity

def headerRegion {base : Val} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 8 16

def successWritten {base : Val} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 8 (32 + call.plaintext.bytes.size)

theorem write_word_keeps {base : Val} (call : Invocation base) (off : Nat) (fit : off + 8 ≤ call.outputExtent)
    (m : Mem) (v : Val) (p : Val) (away : ¬(regionSlice (outputBuffer call.cpu call.outputExtent) off 8).Contains p) :
    (m.writeSize .q (call.cpu.regs.get .r8 + BitVec.ofNat 64 off) v).read p = m.read p := by
  apply MemoryEffect.frame (MemoryEffect.write .q _ v)
  rintro ⟨i, fits, rfl⟩
  exact away (caller_region_contains_offset _
    (regionSlice_valid _ _ _ call.outputAccess.valid fit) i fits)

end Crypto.AES128GCMAE.X86_64
