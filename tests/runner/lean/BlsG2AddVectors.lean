import Reference.BlsG2Add
import Proofs.BlsFpNeg.Limbs

open Crypto.BlsG2Double (Pair Coordinates)
open Crypto.BlsFpNeg (Words modulus)
open EthLib.Cryptography.Bls (G1 G2)

private def words (n : Nat) : Words :=
  ⟨BitVec.ofNat 64 n, BitVec.ofNat 64 (n >>> 64), BitVec.ofNat 64 (n >>> 128),
    BitVec.ofNat 64 (n >>> 192), BitVec.ofNat 64 (n >>> 256), BitVec.ofNat 64 (n >>> 320)⟩

private def encoded (value : Coordinates) : Crypto.BlsG2Neg.Point :=
  let pair (p : Pair) := (⟨(words p.1).bytes, (words p.2).bytes⟩ : Crypto.BlsFp2Add.Element)
  ⟨pair value.1, pair value.2.1, pair value.2.2⟩

private def g : Coordinates := Crypto.BlsG2Double.coordinates (G2.generator : G2)
private def twice : Coordinates := Crypto.BlsG2Double.coordinates (G1.double (G2.generator : G2))
private def inverse : Coordinates := Crypto.BlsG2Double.coordinates (G1.neg (G2.generator : G2))
private def oo : Coordinates := Crypto.BlsG2Double.coordinates (G1.zero : G2)
private def oddInfinity : Coordinates := ((7,13),(19,23),(0,0))

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

open Crypto.BlsG2Add (reference)

example : reference (encoded g) (encoded g) = twice := by decide +kernel
example : reference (encoded g) (encoded inverse) = oo := by decide +kernel
example : reference (encoded oo) (encoded g) = g := by decide +kernel
example : reference (encoded g) (encoded oo) = g := by decide +kernel
example : reference (encoded oddInfinity) (encoded oo) = oo := by decide +kernel
example : reference (encoded oo) (encoded oddInfinity) = oddInfinity := by decide +kernel

-- Generator plus its double, including both nonzero extension coefficients.
example : reference (encoded g) (encoded twice) =
    ((0xcb7e2ff7d2419cbae02fee6c0909a58e1e122fbe08c0968d5d8cfbeba5618e1705faa02905555462aa72412d6d2cf2f, 0x74c8d9ecda090a25fc7646773669028f25879480b8c33a6f07ab0aa29ed13bbdc27c7040530e524122a008b1c0ec0f9),
     (0x4e5c0c0edbeebe44a4dff58e47ab395ff71bc3989d3fee269ff422bc6732eb43c0e06e353ebf0fab5074e9412e99125, 0xcc679f10e86636522735877d1f217381ba6f144774910e7d179bd3f61be27254d912666ecc6ef52d7c40f29d0d3535d),
     (0x70fdc34d478b69cbb71a264188b8f325b0b8ad6d59e261b8809ad63b3eec885f456193a60e9502f141cb1cbf385a6ac, 0x137818ae8bc195dc537cc686d84108e3cc40d265a5f0921cd5da7eadf681c9f62dc36af3a65b7280ccfa61788170b431)) := by decide +kernel

#eval IO.println "BLS G2 addition reference vectors passed"
