import Reference.BlsFp12Mul

open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls.Fp (modulus)
open Crypto.BlsFp12Mul (fromFp12 toFp12)
open Crypto.BlsFp12Conjugate (Element Value)

open EthLib.Cryptography.Bls (Fp12)

private def decode (x : Array Nat) : Fp12 :=
  toFp12 ⟨⟨⟨toLE 48 x[0]!, toLE 48 x[1]!⟩, ⟨toLE 48 x[2]!, toLE 48 x[3]!⟩,
      ⟨toLE 48 x[4]!, toLE 48 x[5]!⟩⟩,
     ⟨⟨toLE 48 x[6]!, toLE 48 x[7]!⟩, ⟨toLE 48 x[8]!, toLE 48 x[9]!⟩,
      ⟨toLE 48 x[10]!, toLE 48 x[11]!⟩⟩⟩

private def encode (x : Fp12) : List Nat :=
  let (((a, b), (c, d), (e, f)), ((g, h), (i, j), (k, l))) := fromFp12 x
  [a, b, c, d, e, f, g, h, i, j, k, l]

-- Use ordinary EthLib multiplication and squaring, independently of the
-- assembly's cyclotomic optimization and top-bit scan.
private def power (one x : Fp12) (e : Nat) : Fp12 := Id.run do
  let mut y := one
  let mut z := x
  for j in [:64] do
    if e.testBit j then y := Fp12.mul y z
    z := Fp12.square z
  return y

def main : IO Unit := do
  let one := decode ((Array.replicate 12 0).set! 0 (2^384 % modulus))
  -- Subgroup element from BlsFp12CyclotomicPowVectors and its first powers.
  let generator := decode #[
    0x9a26fac483939c7f02b2482737b04f22d78413af8cbf4a6df1c7f65f2f3b21519e97775aa6ce6dbaf29b0561f5674e1,
    0x175d1c58fadb192e0c455d9b2675f867848440f84783215755495e26cd29fe44a7dc7e2c6c3b1c06884fe04afc76d9c5,
    0x22205b4e84311b2b9bb11a6a3644fd868df4330b56a5e4573d6be8ec0fedb40e38e26d28fedff3fee223173fca9cff,
    0x16e4541c4cffe0793219a4e1c514d152d3716d584993a3c6ab921ba4b17e111096d1f00a9565e1933484a84c3637c940,
    0x1247b3e4445c309c7ddd07adefd2c52b8c06a0d4f1f89906b68f8a4c317b0051be90a00c296a2bdcfd6ab207310bfb86,
    0x77b74f635ddee2e91447914355bfe6677364885bb65c53d46fbceff7e01f2ac3a6970c60b5d1ab426d8c5807713c0ba,
    0xb2648a6691120b5e2e804455d217ff8cd39e9f6e738fc09de4d20dcd2c22e5d9aa81bb7e43aa0f41ea16396025ffcf1,
    0x55335043cc1ff783b424259768c9b118debc261bbac552d796130764a575a67d5c6920d49c72b048203b20dc2804441,
    0x2e201fb51ef731b0bd5c3ea875d398bf473d77cde0db6ce62bf4bc41839f72db4904b359fce276758f0d1a3f9547335,
    0x1349d49c2d74cd08889e9e93ff5cd8e49c482b4f79d38d6421a83dff634abb6cf0db12c43cf7269df53d9c676194056e,
    0xfa5c0e51efbb1ede0f863d8a6c7f8d272eb6e9715bc59e4f5aa3cd6420034e320ece30f9dea90835e9a8aff8803f5d7,
    0x6c9c417ecc3d916874b79f41b034822c3fdfe42bf7ea10e574b455f789eaa1347945954088c839ee6b5dcf9fafb60dd]
  let mut x := one
  for i in [:6] do
    if i == 5 then x := decode (Array.replicate 12 0)
    for e in [0, 1, 2, 3, 5, 7, 8, 15, 17, 31, 2^32-1, 2^32, 2^32+1,
              0x5555555555555555, 0xaaaaaaaaaaaaaaaa, 2^63-1, 2^63, 2^63+1,
              0xd201000000010000, 2^64-1] do
      let row := encode x ++ [e] ++ encode (power one x e)
      IO.println (String.intercalate " " (row.map toString))
    x := Fp12.mul x generator
