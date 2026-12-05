import Reference.BlsFp12Mul

namespace Crypto.BlsFp12MulLine

open Crypto.BlsFp12Conjugate (Element Value)
open Crypto.BlsFp12Mul (toFp12 fromFp12)
open Crypto.BlsFp6Mul (toFp2)
open Crypto.BlsFp6MulV (representative)
open EthLib.Cryptography.Bls (Fp12 Fp2)

structure Line where
  c0 : Crypto.BlsFp2Add.Element
  c2 : Crypto.BlsFp2Add.Element
  c3 : Crypto.BlsFp2Add.Element

/-- The line polynomial is c0 + c2·w² + c3·w³, with w² = v. -/
def toFp12Line (line : Line) : Fp12 :=
  ⟨⟨toFp2 (representative line.c0), toFp2 (representative line.c2), EthLib.Cryptography.Fp2.zero⟩,
   ⟨EthLib.Cryptography.Fp2.zero, toFp2 (representative line.c3), EthLib.Cryptography.Fp2.zero⟩⟩

/-- Multiply the decoded accumulator by the decoded line using pinned EthLib. -/
def reference (accumulator : Element) (line : Line) : Value :=
  fromFp12 (Fp12.mul (toFp12 accumulator) (toFp12Line line))

end Crypto.BlsFp12MulLine
