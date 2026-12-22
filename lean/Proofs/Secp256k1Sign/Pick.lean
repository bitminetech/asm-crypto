import Proofs.Secp256k1Sign.Reduction
import Proofs.Secp256k1Sign.Selection

namespace Crypto.Secp256k1.Sign
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero valid)
open Crypto.P256.ModAdd (Words)
open EthLib.Cryptography.Secp256k1 (Fn)

def bit64 (b : Bool) : BitVec 64 := if b then 1 else 0

def nonzero (x : Words) := limbOr x != 0#64

theorem nonzero_value (x : Words) : nonzero x = decide (x.value ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [nonzero, bne_iff_ne, ne_eq, limbOr_zero, decide_eq_true_eq]

def eligible (nonce : Nat) (x s : Words) : Bool :=
  valid nonce && nonzero (reduceOrder x) && nonzero s

theorem eligible_draw (d e : Fn) (nonce : Nat) (x s : Words)
    (point : x.value = generatorX (operand nonce))
    (signature : s.value = scalarCalls (x.value % order) d.val e.val (operand nonce).val) :
    eligible nonce x s = (draw d e nonce).full := by
  rw [eligible, nonzero_value, nonzero_value, reduceOrder_value, signature, point]
  rfl

theorem pick_bits (old fresh : Bool) :
    bit64 fresh &&& ~~~bit64 old = bit64 (fresh && !old) ∧
    bit64 old ||| bit64 (fresh && !old) = bit64 (old || (fresh && !old)) := by
  cases old <;> cases fresh <;> decide

theorem pick_draw (a : Slots) (d e : Fn) (nonce : Nat) (x s : Words)
    (point : x.value = generatorX (operand nonce))
    (signature : s.value = scalarCalls (x.value % order) d.val e.val (operand nonce).val) :
    let take := eligible nonce x s && !a.full
    a.merge (draw d e nonce) =
      ⟨a.full || take, if take then BitVec.ofNat 256 x.value else a.x,
        if take then BitVec.ofNat 256 s.value else a.s⟩ := by
  rw [eligible_draw d e nonce x s point signature]
  simp only [Slots.merge, selectWord_eq, draw, signature, point]

end Crypto.Secp256k1.Sign
