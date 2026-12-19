import EthLib.Cryptography.Secp256k1.Sign

namespace Crypto.Secp256k1.Sign

open EthLib.Cryptography.Secp256k1 (Fn Secp256k1Error)
open EthLib.Cryptography.Rfc6979 (int2octets)

abbrev Raw := Except Secp256k1Error (Fn × Fn × Bool)

inductive Result where
  | invalidKey
  | noNonce
  | unrecoverable
  | signature (r s : Fn)

def Result.status : Result → Nat
  | .invalidKey => 4
  | .noNonce => 22
  | .unrecoverable => 23
  | .signature .. => 0

def Result.output : Result → Option ByteArray
  | .signature r s => some (int2octets r.val ++ int2octets s.val)
  | _ => none

def encode : Raw → Result
  | .ok (r,s,_) => .signature r s
  | .error .noNonce => .noNonce
  | .error .unrecoverableNonce => .unrecoverable
  | .error _ => .invalidKey

def reference (key hash : Vector UInt8 32) : Result :=
  let x := EthLib.Base.ByteOrder.ofBE key.toList
  if h : x < Fn.modulus then
    encode (EthLib.Cryptography.Secp256k1.Ecdsa.sign ⟨x,h⟩ hash)
  else .invalidKey

end Crypto.Secp256k1.Sign
