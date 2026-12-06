import Proofs.AES128GCMAE.ARMHashCompose
import Proofs.AES128GCMAE.ARMWriteback

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.Reference (gcmBlockValue gcmTag aes128Expand)
open EthLib.Base.ByteOrder (ofBE ofBE_lt toBE toBE_ofBE)
open EthLib.Cryptography.Aes (Block)
open AES128GHASH.ARM64 (limbsAt)

private theorem rev_xor (a b : BitVec 64) : rev64 (a ^^^ b) = rev64 a ^^^ rev64 b := by
  simp only [rev64, BitVec.extractLsb'_xor, ← BitVec.xor_append]

private theorem pack_xor (a b c d : BitVec 64) : (a ^^^ c) ++ (b ^^^ d) = (a ++ b) ^^^ (c ++ d) := by
  exact BitVec.xor_append.symm

private theorem block_decode_encode (block : Block) : toBE 16 (gcmBlockValue block).toNat = block := by
  have fits : ofBE block.toList < 2 ^ 128 := by
    simpa only [Vector.length_toList] using ofBE_lt block.toList
  rw [gcmBlockValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, toBE_ofBE]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4100000 in
private theorem tag_stored_words (s : State) :
    (wroteTag s).read64 (tagAddress s) = (s.mem.read64 (s.sp + 768#64) ^^^ s.mem.read64 (s.sp + 720#64)) ∧
    (wroteTag s).read64 (tagAddress s + 8#64) = (s.mem.read64 (s.sp + 776#64) ^^^ s.mem.read64 (s.sp + 728#64)) := by
  let word (i : Nat) : Addr := if i = 0 then s.mem.read64 (s.sp + 768#64) ^^^ s.mem.read64 (s.sp + 720#64)
    else s.mem.read64 (s.sp + 776#64) ^^^ s.mem.read64 (s.sp + 728#64)
  have stored : wroteTag s = writeWords s.mem (tagAddress s) word 2 := by
    simp only [wroteTag, writeWords, word, Nat.reduceMul, BitVec.add_zero, if_true,
      Nat.one_ne_zero, if_false]
  have first := writeWords_word s.mem (tagAddress s) word 2 0 (by decide) (by decide)
  have second := writeWords_word s.mem (tagAddress s) word 2 1 (by decide) (by decide)
  change (writeWords s.mem (tagAddress s) word 2).read64 (tagAddress s + 0#64) = word 0 at first
  change (writeWords s.mem (tagAddress s) word 2).read64 (tagAddress s + 8#64) = word 1 at second
  rw [BitVec.add_zero] at first
  simp only [word, if_true, Nat.one_ne_zero, if_false] at first second
  rw [stored]
  exact ⟨first, second⟩

private theorem tag_accumulators (s : State) :
    gcmBlockValue (blockAt (wroteTag s) (tagAddress s)) =
      (limbsAt s.mem (s.sp + 768#64)).pack ^^^ (limbsAt s.mem (s.sp + 720#64)).pack := by
  rw [← limbs_block_value]
  obtain ⟨first, second⟩ := tag_stored_words s
  simp only [limbsAt, AES128GHASH.Limbs.pack, first, second, BitVec.add_assoc, BitVec.reduceAdd, rev_xor]
  exact pack_xor _ _ _ _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
theorem written_tag {base : Addr} (call : Invocation base) {s : State}
    (state : HashPrefix call s (authenticationValue call)) :
    blockAt (wroteTag s) (tagAddress s) =
      gcmTag (aes128Expand call.key) call.iv call.associated.bytes (referenceCiphertext call) := by
  rw [← block_decode_encode (blockAt (wroteTag s) (tagAddress s)), tag_accumulators, state.stack,
    state.accumulator, limbs_block_value, state.mask]
  simp only [gcmTag, authenticationValue, hashKeyValue, ciphertext_reference_size]

end Crypto.AES128GCMAE.ARM64
