import Reference.ModularAdd

namespace Crypto.Ed25519.ScalarAdd

open EthLib.Base.ByteOrder (ofLE toLE)
open Crypto.P256.ModAdd (NumberBytes referenceBytes)

/-- RFC 8032 §5.1: the order of the Ed25519 base point. -/
def order : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

def orderBytes : NumberBytes := toLE 32 order

/-- RFC 8032 §5.1.6 scalar combination, restricted to the modular addition step. -/
def rfcAdd (a b : NumberBytes) : NumberBytes :=
  toLE 32 ((ofLE a + ofLE b) % order)

theorem orderBytes_value : ofLE orderBytes = order := by
  rw [orderBytes, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt]
  decide

theorem generic_at_order (a b : NumberBytes) :
    referenceBytes a b orderBytes = rfcAdd a b := by
  simp [referenceBytes, rfcAdd, orderBytes_value]

end Crypto.Ed25519.ScalarAdd
