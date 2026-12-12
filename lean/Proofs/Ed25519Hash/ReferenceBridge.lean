import Reference.Ed25519HashRFC
import Reference.SHA512Update
import Proofs.SHA512OneShot.EthLibDigest

namespace Crypto.Ed25519.Hash

open Crypto.Reference

def initial : SHA512Final.Input :=
  ⟨SHA512Block.initial, 0#64, #v[]⟩

theorem input_eq_of_components (a b : SHA512Final.Input) (chain : a.chain = b.chain)
    (count : a.count = b.count) (tail : a.tail.toArray = b.tail.toArray) : a = b := by
  cases a with
  | mk ac an atail =>
    cases b with
    | mk bc bn btail =>
      dsimp at chain count tail
      subst bc bn
      cases Vector.toArray_inj.mp tail
      rfl

theorem prefix_update_count (prefixBytes : Array UInt8)
    (fit : initial.count.toNat + prefixBytes.size < 2 ^ 64) :
    (SHA512Update.update initial prefixBytes fit).2.count.toNat = prefixBytes.size := by
  simpa [initial, SHA512Update.update] using SHA512Update.count_exact initial prefixBytes fit

theorem prefix_update_chain (prefixBytes : Array UInt8) (short : prefixBytes.size < 128)
    (fit : initial.count.toNat + prefixBytes.size < 2 ^ 64) :
    (SHA512Update.update initial prefixBytes fit).2.chain = SHA512Block.initial := by
  simp [SHA512Update.update, SHA512Update.chain, SHA512Update.pending, initial,
    Nat.div_eq_of_lt short, Crypto.Reference.SHA512Blocks.readBlocks,
    Crypto.Reference.SHA512Blocks.compressBlocks]

theorem prefix_update_tail (prefixBytes : Array UInt8) (short : prefixBytes.size < 128)
    (fit : initial.count.toNat + prefixBytes.size < 2 ^ 64) :
    (SHA512Update.update initial prefixBytes fit).2.tail.toArray = prefixBytes := by
  apply Array.ext
  · simp [prefix_update_count prefixBytes fit, Nat.mod_eq_of_lt short]
  intro i hi hp
  simp [SHA512Update.update, SHA512Update.tail, SHA512Update.pending, initial,
    Nat.div_eq_of_lt short]

set_option maxHeartbeats 1000000 in
theorem streaming_agrees (prefixBytes message : Array UInt8) (short : prefixBytes.size < 128)
    (fit₁ : initial.count.toNat + prefixBytes.size < 2 ^ 64)
    (fit₂ : (SHA512Update.update initial prefixBytes fit₁).2.count.toNat + message.size < 2 ^ 64) :
    (0, (SHA512Final.finalize
      (SHA512Update.update (SHA512Update.update initial prefixBytes fit₁).2 message fit₂).2).2.2) =
      Crypto.Reference.Ed25519HashRFC.reference ⟨prefixBytes⟩ ⟨message⟩ := by
  let state := (SHA512Update.update initial prefixBytes fit₁).2
  let result := (SHA512Update.update state message fit₂).2
  have pending : SHA512Update.pending state message = prefixBytes ++ message := by
    rw [SHA512Update.pending, prefix_update_tail prefixBytes short fit₁]
  have count : result.count.toNat = (prefixBytes ++ message).size := by
    change (SHA512Update.count state message).toNat = _
    rw [SHA512Update.count_exact state message fit₂, prefix_update_count prefixBytes fit₁,
      Array.size_append]
  have chain : result.chain = Crypto.Reference.SHA512Blocks.compressBlocks SHA512Block.initial
      (SHA512Digest.messageBlocks (prefixBytes ++ message)) := by
    change SHA512Update.chain state message = _
    rw [SHA512Update.chain, pending, prefix_update_chain prefixBytes short fit₁]
    simp only [Crypto.Reference.SHA512Blocks.readBlocks, SHA512Digest.messageBlocks,
      Nat.mul_comm 128]
  have tail : result.tail.toArray = SHA512Digest.remainder (prefixBytes ++ message) := by
    apply Array.ext
    · simp only [Vector.size_toArray, count, SHA512Digest.remainder_size]
    intro i hl hr
    change (SHA512Update.tail state message fit₂).toArray[i] = _
    simp only [SHA512Update.tail, Vector.getElem_toArray, Vector.getElem_ofFn,
      SHA512Digest.remainder, Array.getElem_extract, Nat.mul_comm 128]
    congr 1
    all_goals simp only [pending]
  change (0, (SHA512Final.finalize result).2.2) = _
  rw [SHA512Final.digest_eq_whole result (prefixBytes ++ message) count tail chain]
  unfold Ed25519HashRFC.reference
  have combined : (⟨prefixBytes⟩ : ByteArray) ++ ⟨message⟩ = ⟨prefixBytes ++ message⟩ := by
    exact ByteArray.ext (by simp only [ByteArray.data_append])
  rw [combined, SHA512Digest.upstream_hash]

theorem byteList_agrees (prefixBytes : ByteArray) (message : ByteList)
    (length : prefixBytes.size = 32 ∨ prefixBytes.size = 64)
    (fit : prefixBytes.size + message.bytes.size < 2 ^ 64) :
    let prefixFits : initial.count.toNat + prefixBytes.data.size < 2 ^ 64 := by
      change 0 + prefixBytes.size < 2 ^ 64
      omega
    let afterPrefix := (SHA512Update.update initial prefixBytes.data prefixFits).2
    let messageFits : afterPrefix.count.toNat + message.bytes.data.size < 2 ^ 64 := by
      rw [prefix_update_count prefixBytes.data prefixFits]
      exact fit
    (0, (SHA512Final.finalize (SHA512Update.update afterPrefix message.bytes.data messageFits).2).2.2) =
      Ed25519HashRFC.reference prefixBytes message.bytes := by
  intro prefixFits _ messageFits
  apply streaming_agrees _ _ _ prefixFits messageFits
  change prefixBytes.size < 128
  omega

end Crypto.Ed25519.Hash
