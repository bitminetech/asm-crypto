import Proofs.Secp256k1Sign.ScalarState
import Proofs.Secp256k1Sign.Stable

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.ARM64.Imported (caller_outside_delta)

structure ChoiceWrite (m n : Memory) (sp : BitVec 64) (depth : Nat) : Prop where
  space : Space sp depth
  outside : ∀ p, 64 ≤ (p - (sp + 128#64)).toNat →
    32 ≤ (p - (sp + 744#64)).toNat → n.cells p = m.cells p

variable {m n : Memory} {sp : BitVec 64} {depth : Nat}

theorem ChoiceWrite.stable (h : ChoiceWrite m n sp depth) : Stable m n sp depth := by
  intro p away
  have a := h.space.slot 128 64 (by decide)
  have b := h.space.slot 744 32 (by decide)
  exact h.outside p (caller_outside_delta _ a.1 p (fun hit => away (a.2 _ hit)))
    (caller_outside_delta _ b.1 p (fun hit => away (b.2 _ hit)))

theorem ChoiceWrite.frame {d e} (h : ChoiceWrite m n sp depth) (frame : SigningFrame m sp d e) :
    SigningFrame n sp d e := by
  apply frame.keep
  intro i member
  apply h.outside <;> bv_omega

theorem ChoiceWrite.mac {k v} (h : ChoiceWrite m n sp depth) (mac : MacState m sp k v ByteArray.empty) :
    MacState n sp k v ByteArray.empty := by
  apply mac.keep
  intro i member
  change i < 121 + 0 at member
  apply h.outside <;> bv_omega

end Crypto.Secp256k1.Sign
