import Reference.BlsFp2Inverse
import EthLib.Cryptography.Bls.Fp2

namespace Crypto.BlsFp2Sqrt

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Mul (toFp2 fromFp2)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp Fp2)

def reference (a : Element) : Option (Nat × Nat) :=
  (EthLib.Cryptography.Fp2.sqrt (toFp2 (ofLE a.c0, ofLE a.c1) : Fp2 Fp)).map fromFp2

end Crypto.BlsFp2Sqrt
