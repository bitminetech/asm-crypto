import Reference.Ed25519ScalarReduce
import Reference.Ed25519ScalarAdd

namespace Crypto.Ed25519.ScalarReduce

open EthLib.Base.ByteOrder (ofLE toLE)

/-- Reduction of a full 64-byte little-endian integer modulo the RFC 8032
base-point order. The RFC 8032 text and order are pinned in ScalarAdd. -/
def rfcReduce (input : Vector UInt8 64) : Vector UInt8 32 :=
  toLE 32 (ofLE input % Crypto.Ed25519.ScalarAdd.order)

theorem order_eq_rfc : order = Crypto.Ed25519.ScalarAdd.order := rfl

theorem reference_eq_rfc (input : Vector UInt8 64) : reference input = rfcReduce input := by
  rfl

end Crypto.Ed25519.ScalarReduce
