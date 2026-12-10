import Reference.Ed25519ScalarAdd
import Proofs.Ed25519ScalarReduce.Modulus

namespace Crypto.Ed25519.ScalarAdd

/-- The first 32 bytes of the linked reduction/signing modulus record are RFC 8032 L. -/
theorem caller_record_is_order :
    Crypto.Ed25519.ScalarReduce.encodeRecord.take 32 = orderBytes.toList := by
  decide +kernel

end Crypto.Ed25519.ScalarAdd
