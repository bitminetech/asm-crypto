import Proofs.Poly1305.AeadContract
import Proofs.HMACSHA256.EncodedByteList
import Proofs.Poly1305.Tag

namespace Crypto.Poly1305

open Crypto.ChaCha20 (readBytes)
open Crypto.ARM64.Imported (address_delta)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells read64_byte)
open EthLib.Base (packBytes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.ChaCha20Poly1305 (Key Nonce poly1305Key)

theorem key_block_bytes (m : Arm64.Memory) (p : Word) (key : Key) (nonce : Nonce)
    (output : readBytes m p 64 = Crypto.Reference.chacha20Block key 0 nonce) :
    readBytes m p 32 = poly1305Key key nonce := by
  apply Vector.ext
  intro i inside
  have element := congrArg (fun v : Vector UInt8 64 => v[i]'(by omega)) output
  simpa only [poly1305Key, Vector.getElem_ofFn, readBytes] using element

structure AeadPolyState (m : Arm64.Memory) (p : Word) (key : KeyWords) (acc : Nat) : Prop where
  keyWords : ∀ i, 3 ≤ i → i < 8 → m.read64 (p + BitVec.ofNat 64 (8 * i)) = initWord key i
  value : stateAccumulator m p = acc
  bound : acc < 4 * radix ^ 2 + radix

theorem AeadPolyState.initialized (m : Arm64.Memory) (p : Word) (key : KeyWords) :
    AeadPolyState (initStateMemory m p key) p key 0 := by
  have word (i : Nat) (hi : i < 8) := initStateMemory_limb m p key i hi
  refine ⟨fun i _ hi => word i hi, ?_, by decide⟩
  rw [stateAccumulator,
    show (initStateMemory m p key).read64 p = 0#64 by simpa [initWord] using word 0 (by decide),
    show (initStateMemory m p key).read64 (p + 8#64) = 0#64 by simpa [initWord] using word 1 (by decide),
    show (initStateMemory m p key).read64 (p + 16#64) = 0#64 by simpa [initWord] using word 2 (by decide)]
  rfl

theorem AeadPolyState.with_value {m out : Arm64.Memory} {p : Word} {key : KeyWords} {before after : Nat}
    (state : AeadPolyState m p key before) (value : stateAccumulator out p = after)
    (limit : after < 4 * radix ^ 2 + radix)
    (untouched : ∀ i, 24 ≤ i → i < 64 → out.cells (p + BitVec.ofNat 64 i) = m.cells (p + BitVec.ofNat 64 i)) :
    AeadPolyState out p key after := by
  refine ⟨?_, value, limit⟩
  intro i first last
  rw [← state.keyWords i first last]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have := j.isLt
  exact untouched (8 * i + j.val) (by omega) (by omega)

theorem AeadPolyState.preserved {m out : Arm64.Memory} {p : Word} {key : KeyWords} {acc : Nat}
    (state : AeadPolyState m p key acc)
    (untouched : ∀ i < 64, out.cells (p + BitVec.ofNat 64 i) = m.cells (p + BitVec.ofNat 64 i)) :
    AeadPolyState out p key acc := by
  have word (i : Nat) (hi : i + 8 ≤ 64) :
      out.read64 (p + BitVec.ofNat 64 i) = m.read64 (p + BitVec.ofNat 64 i) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have := j.isLt
    exact untouched _ (by omega)
  have low : out.read64 p = m.read64 p := by simpa using word 0 (by decide)
  apply state.with_value _ state.bound (fun i _ => untouched i)
  rw [stateAccumulator, low, word 8 (by decide), word 16 (by decide)]
  exact state.value

theorem AeadPolyState.addend {m : Arm64.Memory} {p : Word} {key : KeyWords} {acc : Nat}
    (state : AeadPolyState m p key acc) :
    stateAddend m p = packWords key.addLo key.addHi := by
  rw [stateAddend]
  change packWords (m.read64 (p + BitVec.ofNat 64 48)) (m.read64 (p + BitVec.ofNat 64 56)) = _
  rw [state.keyWords 6 (by decide) (by decide), state.keyWords 7 (by decide) (by decide)]
  rfl

theorem AeadPolyState.aead_tag_eq {m block : Arm64.Memory} {p keyPtr : Word}
    (key : Key) (nonce : Nonce) (aad ciphertext : ByteArray)
    (derived : readBytes block keyPtr 32 = poly1305Key key nonce)
    (state : AeadPolyState m p (readKeyWords block keyPtr)
      (aeadAccumulator (initWord (readKeyWords block keyPtr) 3).toNat
        (initWord (readKeyWords block keyPtr) 4).toNat aad ciphertext)) :
    toLE 16 (stateAccumulator m p % modulus + stateAddend m p) =
      EthLib.Cryptography.ChaCha20Poly1305.poly1305 (poly1305Key key nonce)
        (EthLib.Cryptography.ChaCha20Poly1305.macData aad ciphertext) := by
  rw [state.value, state.addend]
  have clamped := readKeyWords_clamp block keyPtr
  have addend := readKeyWords_addend block keyPtr
  rw [derived] at clamped addend
  exact aead_tag key nonce aad ciphertext _ _ _ clamped (clampHigh_divisible _) addend

theorem encoded_payload_data {m : Arm64.Memory} {p : Word} {value : Crypto.Reference.ByteList}
    (encoding : EncodedByteList m p value) :
    messageAt m (p + BitVec.ofNat 64 value.offset) value.bytes.size = value.bytes := by
  apply ByteArray.ext
  apply Array.ext
  · exact messageAt_size _ _ _
  · intro i hi hj
    change (messageAt m (p + BitVec.ofNat 64 value.offset) value.bytes.size)[i]'hi = value.bytes[i]'hj
    rw [messageAt_get, BitVec.add_assoc, ← BitVec.ofNat_add, encoding.bytes ⟨i, hj⟩, getElem!_pos value.bytes i hj]

theorem word_le_byte (n : Nat) (fits : n < 2 ^ 64) (i : Fin 8) :
    (UInt8.ofBitVec ((BitVec.ofNat 64 n).extractLsb' (8 * i.val) 8)) = (toLE 8 n)[i.val] := by
  apply UInt8.toNat_inj.mp
  simp only [toLE, Vector.getElem_ofFn, UInt8.toNat_ofBitVec, UInt8.toNat_ofNat]
  change ((n % 2 ^ 64) >>> (8 * i.val)) % 2 ^ 8 = _
  rw [Nat.mod_eq_of_lt fits]
  rfl

theorem aead_length_block_bytes (m : Arm64.Memory) (p : Word) (aad ciphertext : ByteArray)
    (a : aad.size < 2 ^ 64) (c : ciphertext.size < 2 ^ 64)
    (lo : m.read64 p = BitVec.ofNat 64 aad.size)
    (hi : m.read64 (p + 8#64) = BitVec.ofNat 64 ciphertext.size) :
    messageAt m p 16 = aeadLengthBlock aad ciphertext := by
  have size : (aeadLengthBlock aad ciphertext).size = 16 := by simp [aeadLengthBlock, ByteArray.size_append, packBytes]
  apply ByteArray.ext
  apply Array.ext
  · exact (messageAt_size m p 16).trans size.symm
  · intro i left right
    change (messageAt m p 16)[i]'left = (aeadLengthBlock aad ciphertext)[i]'right
    rw [messageAt_get]
    have bound : i < 16 := by simpa using left
    unfold aeadLengthBlock
    by_cases first : i < 8
    · rw [ByteArray.getElem_append_left (by simpa [packBytes] using first)]
      rw [← read64_byte m p ⟨i, first⟩, lo]
      exact word_le_byte _ a ⟨i, first⟩
    · let lane : Fin 8 := ⟨i - 8, by omega⟩
      have address : p + BitVec.ofNat 64 i = p + 8#64 + BitVec.ofNat 64 lane.val := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        dsimp [lane]
        omega
      rw [ByteArray.getElem_append_right (by simp [packBytes]; omega), address,
        ← read64_byte m (p + 8#64) lane, hi]
      exact word_le_byte _ c lane

end Crypto.Poly1305
