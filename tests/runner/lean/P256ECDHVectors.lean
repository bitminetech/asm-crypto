import Reference.P256ECDH

open Crypto.P256.ECDH
open EthLib.Cryptography.Secp256r1 (Fp Fn)

private def prime := Fp.modulus
open EthLib.Base.ByteOrder (toBE)

private def gx : Nat := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
private def gy : Nat := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

private def key (tag : UInt8) (x y : Nat) : Vector UInt8 65 :=
  #v[tag] ++ toBE 32 x ++ toBE 32 y

#guard reference (key 4 gx gy) (toBE 32 1) == .shared (toBE 32 gx)
#guard reference (key 4 gx (prime - gy)) (toBE 32 2) ==
  .shared (toBE 32 0x7cf27b188d034f7e8a52380304b51ac3c08969e277f21b35a60b48fc47669978)
#guard reference (key 4 gx gy) (toBE 32 0) == .invalidScalar
#guard reference (key 4 gx gy) (toBE 32 Fn.modulus) == .invalidScalar
#guard reference (key 2 gx gy) (toBE 32 0) == .invalidPeer
#guard reference (key 4 prime gy) (toBE 32 Fn.modulus) == .invalidPeer
#guard reference (key 4 gx (gy + 1)) (toBE 32 1) == .invalidPeer
