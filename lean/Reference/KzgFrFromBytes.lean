import Reference.KzgFrFromDigest

namespace Crypto.Kzg.FrFromBytes

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open Crypto.Kzg.FrFromDigest (digestValue)

/-- Parse a canonical big-endian KZG scalar and return its Montgomery representation. -/
def parse (input : ScalarBytes) : Option ScalarBytes :=
  if digestValue input < modulus then some (Crypto.Kzg.FrFromDigest.referenceBytes input) else none

def status (input : ScalarBytes) : BitVec 64 := if (parse input).isSome then 0 else 10

theorem parse_valid (input : ScalarBytes) (valid : digestValue input < modulus) :
    parse input = some (Crypto.Kzg.FrFromDigest.referenceBytes input) := by simp [parse, valid]

theorem parse_invalid (input : ScalarBytes) (invalid : modulus ≤ digestValue input) :
    parse input = none := by simp [parse, Nat.not_lt.mpr invalid]

theorem status_valid (input : ScalarBytes) (valid : digestValue input < modulus) : status input = 0 := by
  simp [status, parse_valid input valid]

theorem status_invalid (input : ScalarBytes) (invalid : modulus ≤ digestValue input) : status input = 10 := by
  simp [status, parse_invalid input invalid]

end Crypto.Kzg.FrFromBytes
