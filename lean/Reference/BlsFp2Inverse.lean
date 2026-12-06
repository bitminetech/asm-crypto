import Reference.BlsFpInverse

namespace Crypto.BlsFp2Inverse

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Mul (toFp2 fromFp2)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography (Fp2)

def reference (a : Element) : Nat × Nat :=
  fromFp2 (Fp2.inverse (toFp2 (ofLE a.c0, ofLE a.c1)))

end Crypto.BlsFp2Inverse
