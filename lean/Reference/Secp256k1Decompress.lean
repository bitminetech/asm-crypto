import Reference.Secp256k1LiftX

namespace Crypto.Secp256k1.Decompress

open EthLib.Cryptography.Secp256k1 (Point)
open EthLib.Base.ByteOrder (toBE)

def encode (xy : Nat × Nat) : Vector UInt8 64 :=
  toBE 32 xy.1 ++ toBE 32 xy.2

def reference (v : Vector UInt8 33) : Option (Vector UInt8 64) :=
  match (Point.decode ⟨v.toArray⟩).toOption with
  | some (.affine x y) => some (encode (x.val, y.val))
  | _ => none

end Crypto.Secp256k1.Decompress
