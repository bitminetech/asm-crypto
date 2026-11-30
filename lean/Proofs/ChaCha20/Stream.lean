import Reference.ChaCha20
import EthLib.Cryptography.Proofs.ChaCha20Poly1305

namespace Crypto.ChaCha20

open EthLib.Base (byteAtOrZero)
open EthLib.Cryptography.ChaCha20Poly1305 (Key Nonce State doubleRound initialState serializeState
  crypt_eq_ok_iff)

def rounds : Nat → State → State
  | 0, s => s
  | n + 1, s => rounds n (doubleRound s)

private theorem rounds_fold (n : Nat) (state : State) :
    (List.replicate n ()).foldl (fun s _ => doubleRound s) state = rounds n state := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, rounds, ih]

theorem block_from_rounds (key : Key) (counter : UInt32) (nonce : Nonce) :
    let initial := initialState key counter nonce
    Crypto.Reference.chacha20Block key counter nonce =
      serializeState (Vector.zipWith (· + ·) (rounds 10 initial) initial) := by
  dsimp [Crypto.Reference.chacha20Block, EthLib.Cryptography.ChaCha20Poly1305.block]
  rw [← rounds_fold]
  rfl

/-- Each consumed block has a distinct, in-range counter. The increment
after the last block may wrap since it is never used again. -/
theorem active_counter (counter : UInt32) {count j : Nat}
    (valid : counter.toNat + (count + 63) / 64 ≤ 2 ^ 32) (inside : j < count) :
    (counter + UInt32.ofNat (j / 64)).toNat = counter.toNat + j / 64 := by
  have hj : j / 64 < (count + 63) / 64 := by omega
  have h : counter.toNat + j / 64 < 2 ^ 32 := by omega
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : j / 64 < 2 ^ 32), Nat.mod_eq_of_lt h]

theorem offset_in_block (blockIndex byte : Nat) (inside : byte < 64) :
    (64 * blockIndex + byte) / 64 = blockIndex ∧ (64 * blockIndex + byte) % 64 = byte := by
  omega

/-- A native streaming loop can establish the byte formula once per chunk,
with block index `i` and local byte index `j`. This bridge assembles the
full result using EthLib's own specification theorem for `crypt`. -/
theorem xor_from_chunks (key : Key) (counter : UInt32) (nonce : Nonce)
    (input output : ByteArray)
    (valid : counter.toNat + (input.size + 63) / 64 ≤ 2 ^ 32)
    (length : output.size = input.size)
    (chunks : ∀ i j, ∀ localByte : j < 64, 64 * i + j < input.size →
      byteAtOrZero output (64 * i + j) = byteAtOrZero input (64 * i + j) ^^^
        (Crypto.Reference.chacha20Block key (counter + UInt32.ofNat i) nonce)[j]'localByte) :
    Crypto.Reference.chacha20Xor key counter nonce input = .ok output := by
  apply (crypt_eq_ok_iff key counter nonce input output).2
  refine ⟨valid, length, ?_⟩
  intro k within
  have splitIndex : 64 * (k / 64) + k % 64 = k := by omega
  have combined := chunks (k / 64) (k % 64) (by omega) (by omega)
  simpa only [splitIndex] using combined

end Crypto.ChaCha20
