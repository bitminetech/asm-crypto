import Reference.KzgFrSub

namespace Crypto.Kzg.FrAdd

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open EthLib.Base.ByteOrder (ofLE toLE)

/-- Addition of canonical Montgomery representatives in the BLS12-381 scalar field. -/
def referenceBytes (left right : ScalarBytes) : ScalarBytes :=
  toLE 32 ((ofLE left + ofLE right) % modulus)

end Crypto.Kzg.FrAdd
