import Reference.Poly1305Emit
import Proofs.Poly1305.Tag
import Proofs.Poly1305.Composition

namespace Crypto.Poly1305

open Crypto.ChaCha20 (readBytes)
open Crypto.Reference (poly1305Emit)
open EthLib.Cryptography.ChaCha20Poly1305
  (Key Nonce Tag clampR poly1305Accumulator poly1305 poly1305Key macData)

/-- The accumulator residue and additive key are the two values used by
the pinned EthLib finalization, for any accumulated message. -/
structure EthLibEmitState (mem : Arm64.Memory) (ptr : Word) (key : Key) (message : ByteArray) : Prop where
  accumulator : stateAccumulator mem ptr % modulus = poly1305Accumulator (clampR key) message
  addend : stateAddend mem ptr = keyAddend key

theorem emit_reference_ethlib {mem : Arm64.Memory} {ptr : Word} {key : Key} {message : ByteArray}
    (state : EthLibEmitState mem ptr key message) :
    poly1305Emit (stateAccumulator mem ptr) (stateAddend mem ptr) = poly1305 key message := by
  change EthLib.Base.ByteOrder.toLE 16
    (stateAccumulator mem ptr % modulus + stateAddend mem ptr) = _
  rw [state.accumulator, state.addend]
  rfl

theorem mac_emit_state {mem : Arm64.Memory} {ptr : Word} (key : Key) (message : ByteArray)
    (r0 r1 : Nat) (r : r0 + radix * r1 = clampR key) (clamped : r1 % 4 = 0)
    (accumulator : stateAccumulator mem ptr = macAccumulator r0 r1 message)
    (addend : stateAddend mem ptr = keyAddend key) :
    EthLibEmitState mem ptr key message := by
  refine ⟨?_, addend⟩
  rw [accumulator, macAccumulator_reference _ _ _ clamped, r]

theorem aead_emit_state {mem : Arm64.Memory} {ptr : Word} (key : Key) (nonce : Nonce)
    (aad ciphertext : ByteArray) (r0 r1 : Nat)
    (r : r0 + radix * r1 = clampR (poly1305Key key nonce)) (clamped : r1 % 4 = 0)
    (accumulator : stateAccumulator mem ptr = aeadAccumulator r0 r1 aad ciphertext)
    (addend : stateAddend mem ptr = keyAddend (poly1305Key key nonce)) :
    EthLibEmitState mem ptr (poly1305Key key nonce) (macData aad ciphertext) := by
  refine ⟨?_, addend⟩
  rw [accumulator, aeadAccumulator_reference _ _ _ _ clamped, r]

structure EmitTagMatches (mem : Arm64.Memory) (state : Word) (tag : Tag) : Prop where
  exactBytes : tag = poly1305Emit (stateAccumulator mem state) (stateAddend mem state)
  ethlib : ∀ key message, EthLibEmitState mem state key message → tag = poly1305 key message

theorem emit_tag_matches {mem : Arm64.Memory} {state : Word} {tag : Tag}
    (exactBytes : tag = poly1305Emit (stateAccumulator mem state) (stateAddend mem state)) :
    EmitTagMatches mem state tag :=
  ⟨exactBytes, fun _ _ reachable => exactBytes.trans (emit_reference_ethlib reachable)⟩

end Crypto.Poly1305
