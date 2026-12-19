import EthLib.Cryptography.Secp256r1.Curve

namespace Crypto.P256.Sign

open EthLib.Cryptography.Secp256r1 (Fn Fp domain)
open EthLib.Cryptography.Rfc6979 (int2octets nonceSeed MAX_NONCES)

inductive Result where
  | invalidKey
  | noNonce
  | signature (r s : Fn)

def Result.status : Result → Nat
  | .invalidKey => 4
  | .noNonce => 22
  | .signature .. => 0

def Result.output : Result → Option ByteArray
  | .signature r s => some (int2octets r.val ++ int2octets s.val)
  | _ => none

def encode : Option (Fn × Fn × Fp × Fp) → Result
  | some (r,s,_,_) => .signature r s
  | none => .noNonce

/-- SEC 1 signing on EthLib's P-256 domain with its bounded RFC 6979 generator. -/
def reference (key hash : Vector UInt8 32) : Result :=
  let x := EthLib.Base.ByteOrder.ofBE key.toList
  if h : x < Fn.modulus then
    let d : Fn := ⟨x,h⟩
    if d = 0 then .invalidKey
    else encode (domain.signWith d (Fin.ofNat _ (EthLib.Base.ByteOrder.ofBE hash.toList))
      MAX_NONCES (nonceSeed Fn.modulus d.val hash))
  else .invalidKey

end Crypto.P256.Sign
