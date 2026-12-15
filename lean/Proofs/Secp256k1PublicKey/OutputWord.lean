import Proofs.Secp256k1PublicKey.Arithmetic
import Proofs.KzgCellChallenge.Endian

namespace Crypto.Secp256k1.PublicKey.ARM64

open Arm64
open Crypto.P256.ModAdd (Words)

def outputWord (w : Words) : Nat → BitVec 64
  | 0 => rev64 w.high
  | 1 => rev64 w.midHigh
  | 2 => rev64 w.midLow
  | _ => rev64 w.low

end Crypto.Secp256k1.PublicKey.ARM64
