import Reference.Secp256k1PublicKey
import EthLib.Cryptography.Secp256k1.Encoding

namespace Crypto.Secp256k1.LiftX

open EthLib.Cryptography.Secp256k1 (Fp Point)
open Crypto.Secp256k1.PublicKey (scaled)

def peer (v : Vector UInt8 33) : Option Point :=
  (Point.decode ⟨v.toArray⟩).toOption

def project (x y : Fp) : PointMul.Point := ⟨scaled x.val, scaled y.val, scaled 1⟩

def lift (v : Vector UInt8 33) : Option PointMul.Point :=
  match peer v with
  | some (.affine x y) => some (project x y)
  | _ => none

def reference (v : Vector UInt8 33) : Option (Vector UInt8 96) :=
  (lift v).map PointAdd.encode

end Crypto.Secp256k1.LiftX
