import Reference.P256PointLoad

open Crypto.P256.PointLoad
open EthLib.Base.ByteOrder (toBE toLE)

private def gx : Nat := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
private def gy : Nat := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

private def key (tag : UInt8) (x y : Nat) : Vector UInt8 65 :=
  #v[tag] ++ toBE 32 x ++ toBE 32 y

private def generator : Vector UInt8 96 :=
  toLE 32 0x18905f76a53755c679fb732b7762251075ba95fc5fedb60179e730d418a9143c ++
    toLE 32 0x8571ff1825885d85d2e88688dd21f3258b4ab8e4ba19e45cddf25357ce95560a ++
    toLE 32 0xfffffffeffffffffffffffffffffffff000000000000000000000001

#guard reference (key 4 gx gy) == some generator
#guard (reference (key 4 gx (prime - gy))).isSome
#guard (reference (key 2 gx gy)).isNone
#guard (reference (key 4 prime gy)).isNone
#guard (reference (key 4 gx prime)).isNone
#guard (reference (key 4 gx (gy + 1))).isNone

#eval IO.println "P-256 point-load SEC 1 reference vectors passed"
