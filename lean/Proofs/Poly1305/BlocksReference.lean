import Proofs.Poly1305.EmitReference
import Proofs.Poly1305.MessageMemory

namespace Crypto.Poly1305

open Crypto.Reference (poly1305Emit)
open EthLib.Cryptography.ChaCha20Poly1305 (Key Nonce clampR macData pad16 poly1305 poly1305Accumulator poly1305Key)

/-- The result relation for one call, allowing the native accumulator's bounded,
possibly noncanonical representative. -/
def BlocksRefines (r before : Nat) (data : ByteArray) (pad : Bool) (after : Nat) : Prop :=
  after % modulus = absorb r before (paddedBlocks data pad) % modulus

theorem blocks_emit_bound (h : Nat) (bound : h < 4 * radix ^ 2 + radix) :
    h < 2 * modulus := by
  have limit : 4 * radix ^ 2 + radix ≤ 2 * modulus := by decide
  exact bound.trans_le limit

theorem blocks_empty (r before after : Nat) (pad : Bool)
    (h : BlocksRefines r before ByteArray.empty pad after) : after % modulus = before % modulus := h

theorem blocks_native_empty (m : Arm64.Memory) (p : BitVec 64) (r0 r1 h : Nat) (pad : Bool) :
    nativeAbsorb r0 r1 h (messageChunks (messageAt m p 0)) pad = h := by simp [nativeAbsorb, messageChunks]

theorem blocks_pad16_append (r before after : Nat) (preceding data : ByteArray)
    (aligned : preceding.size % 16 = 0)
    (incoming : before % modulus = poly1305Accumulator r preceding)
    (transition : BlocksRefines r before data true after) :
    after % modulus = poly1305Accumulator r (preceding ++ (data ++ pad16 data)) := by
  unfold BlocksRefines at transition
  rw [transition, paddedBlocks_pad16]
  rw [← absorb_rfc r preceding] at incoming
  have canon : absorb r 0 (rfcBlocks preceding) % modulus = absorb r 0 (rfcBlocks preceding) := by
    rw [absorb_rfc]
    exact Nat.mod_eq_of_lt (EthLib.Cryptography.ChaCha20Poly1305.poly1305Accumulator_lt _ _)
  rw [← absorb_rfc, rfcBlocks_append_aligned _ _ aligned, absorb_append]
  have reduced := EthLib.Cryptography.ChaCha20Poly1305.poly1305Accumulator_lt r (preceding ++ (data ++ pad16 data))
  rw [← absorb_rfc, rfcBlocks_append_aligned _ _ aligned, absorb_append] at reduced
  rw [← Nat.mod_eq_of_lt reduced]
  exact absorb_congr _ (incoming.trans canon.symm)

theorem blocks_marked_tail_append (r before after : Nat) (preceding tail : ByteArray)
    (aligned : preceding.size % 16 = 0) (nonempty : 0 < tail.size) (short : tail.size < 16)
    (incoming : before % modulus = poly1305Accumulator r preceding)
    (transition : BlocksRefines r before (macTail tail) false after) :
    after % modulus = poly1305Accumulator r (preceding ++ tail) := by
  have one : rfcBlocks tail = [littleEndian tail + 256 ^ tail.size] := by
    have count : (tail.size + 15) / 16 = 1 := by omega
    have piece : tail.extract 0 16 = tail := by
      simpa only [max_eq_left (by omega : tail.size ≤ 16)] using
        (ByteArray.extract_zero_max_size (a := tail) (i := 16))
    unfold rfcBlocks rfcBlock blockValue
    rw [count]
    change [littleEndian (tail.extract 0 16) + 256 ^ (tail.extract 0 16).size] = _
    rw [piece]
  have marked : paddedBlocks (macTail tail) false = rfcBlocks tail := by
    rw [one]
    have size := macTail_size tail short
    have count : ((macTail tail).size + 15) / 16 = 1 := by rw [size]
    have piece : (macTail tail).extract 0 16 = macTail tail := by
      simpa only [size, max_self] using
        (ByteArray.extract_zero_max_size (a := macTail tail) (i := 16))
    unfold paddedBlocks blockValue
    rw [count]
    change [littleEndian ((macTail tail).extract 0 16) + 0] = _
    rw [piece, Nat.add_zero, macTail_value]
  unfold BlocksRefines at transition
  rw [transition, marked, ← absorb_rfc, rfcBlocks_append_aligned _ _ aligned, absorb_append]
  have reduced := EthLib.Cryptography.ChaCha20Poly1305.poly1305Accumulator_lt r (preceding ++ tail)
  rw [← absorb_rfc, rfcBlocks_append_aligned _ _ aligned, absorb_append] at reduced
  rw [← Nat.mod_eq_of_lt reduced]
  refine absorb_congr _ ?_
  rw [absorb_rfc]
  exact incoming.trans (Nat.mod_eq_of_lt (EthLib.Cryptography.ChaCha20Poly1305.poly1305Accumulator_lt _ _)).symm

theorem blocks_full_mac (key : Key) (message : ByteArray) (after : Nat)
    (aligned : message.size % 16 = 0)
    (transition : BlocksRefines (clampR key) 0 message true after) :
    poly1305Emit after (keyAddend key) = poly1305 key message := by
  have noPad : pad16 message = ByteArray.empty := by unfold pad16; rw [aligned]; rfl
  have h := blocks_pad16_append (clampR key) 0 after ByteArray.empty message (by decide) rfl transition
  rw [noPad, ByteArray.append_empty, ByteArray.empty_append] at h
  change EthLib.Base.ByteOrder.toLE 16 (after % modulus + keyAddend key) = _
  rw [h]
  rfl

theorem blocks_partial_mac (key : Key) (preceding tail : ByteArray) (mid after : Nat)
    (aligned : preceding.size % 16 = 0) (nonempty : 0 < tail.size) (short : tail.size < 16)
    (full : BlocksRefines (clampR key) 0 preceding true mid)
    (finalStep : BlocksRefines (clampR key) mid (macTail tail) false after) :
    poly1305Emit after (keyAddend key) = poly1305 key (preceding ++ tail) := by
  have noPad : pad16 preceding = ByteArray.empty := by unfold pad16; rw [aligned]; rfl
  have h := blocks_pad16_append (clampR key) 0 mid ByteArray.empty preceding (by decide) rfl full
  rw [noPad, ByteArray.append_empty, ByteArray.empty_append] at h
  change EthLib.Base.ByteOrder.toLE 16 (after % modulus + keyAddend key) = _
  rw [blocks_marked_tail_append _ _ _ _ _ aligned nonempty short h finalStep]
  rfl

theorem blocks_aead (key : Key) (nonce : Nonce) (aad ciphertext : ByteArray) (a b c : Nat)
    (first : BlocksRefines (clampR (poly1305Key key nonce)) 0 aad true a)
    (second : BlocksRefines (clampR (poly1305Key key nonce)) a ciphertext true b)
    (last : BlocksRefines (clampR (poly1305Key key nonce)) b (aeadLengthBlock aad ciphertext) true c) :
    poly1305Emit c (keyAddend (poly1305Key key nonce)) =
      poly1305 (poly1305Key key nonce) (macData aad ciphertext) := by
  let r := clampR (poly1305Key key nonce)
  let p := aad ++ pad16 aad
  let q := ciphertext ++ pad16 ciphertext
  have aligned (data : ByteArray) : (data ++ pad16 data).size % 16 = 0 := by
    simp only [ByteArray.size_append, pad16]
    change (data.size + (Array.replicate ((16 - data.size % 16) % 16) (0 : UInt8)).size) % 16 = 0
    rw [Array.size_replicate]
    omega
  have hA : a % modulus = poly1305Accumulator r p := by
    simpa only [ByteArray.empty_append] using blocks_pad16_append r 0 a ByteArray.empty aad (by decide) rfl first
  have hB : b % modulus = poly1305Accumulator r (p ++ q) :=
    blocks_pad16_append r a b p ciphertext (aligned aad) hA second
  have alignedBoth : (p ++ q).size % 16 = 0 := by
    rw [ByteArray.size_append, Nat.add_mod, aligned aad, aligned ciphertext]
  have size : (aeadLengthBlock aad ciphertext).size = 16 := by simp [aeadLengthBlock, EthLib.Base.packBytes]
  have noPad : pad16 (aeadLengthBlock aad ciphertext) = ByteArray.empty := by unfold pad16; rw [size]; rfl
  have hC := blocks_pad16_append r b c (p ++ q) (aeadLengthBlock aad ciphertext) alignedBoth hB last
  rw [noPad, ByteArray.append_empty] at hC
  have message : (p ++ q) ++ aeadLengthBlock aad ciphertext = macData aad ciphertext := by
    simp [p, q, macData, aeadLengthBlock, ByteArray.append_assoc]
  change EthLib.Base.ByteOrder.toLE 16 (c % modulus + keyAddend (poly1305Key key nonce)) = _
  rw [hC, message]
  rfl

end Crypto.Poly1305
