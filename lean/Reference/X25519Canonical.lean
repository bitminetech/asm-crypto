import Reference.X25519
import Reference.Ed25519Freeze

namespace Crypto.X25519

open Crypto.X25519.Add (modulus)

/-- The linked suffix uses the same two folds and conditional reduction
proved for the Ed25519 field freeze. -/
abbrev canonicalCoordinate := Crypto.Ed25519.Freeze.reduce

theorem canonical_correct (n : Nat) (fits : n < 2 ^ 256) :
    canonicalCoordinate n = n % modulus :=
  Crypto.Ed25519.Freeze.reduce_eq_modulus n fits

end Crypto.X25519
