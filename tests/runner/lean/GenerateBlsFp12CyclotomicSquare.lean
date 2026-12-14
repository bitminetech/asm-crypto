import Reference.BlsFp12Mul

open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls.Fp (modulus)
open Crypto.BlsFp12Mul (fromFp12 toFp12)
open Crypto.BlsFp12Conjugate (Element Value)

private def reference (a : Element) : Value :=
  fromFp12 (EthLib.Cryptography.Bls.Fp12.cyclotomicSquare (toFp12 a))

private def emit (x : Array Nat) : IO Unit := do
  let (((a, b), (c, d), (e, f)), ((g, h), (i, j), (k, l))) := reference
    ⟨⟨⟨toLE 48 x[0]!, toLE 48 x[1]!⟩, ⟨toLE 48 x[2]!, toLE 48 x[3]!⟩,
      ⟨toLE 48 x[4]!, toLE 48 x[5]!⟩⟩,
     ⟨⟨toLE 48 x[6]!, toLE 48 x[7]!⟩, ⟨toLE 48 x[8]!, toLE 48 x[9]!⟩,
      ⟨toLE 48 x[10]!, toLE 48 x[11]!⟩⟩⟩
  IO.println (String.intercalate " " ((x.toList ++ [a,b,c,d,e,f,g,h,i,j,k,l]).map toString))

/-- Zero, sparse basis elements, equal coefficients and dense Montgomery inputs. -/
def main : IO Unit := do
  let zero := Array.replicate 12 0
  emit zero
  for k in [1, 2^384 % modulus, modulus - 1] do
    for i in [:12] do
      emit (zero.set! i k)
    emit (Array.replicate 12 k)
  let mut seed := 38112
  for _ in [:60] do
    let mut x := #[]
    for _ in [:12] do
      seed := (seed * seed + 29) % modulus
      x := x.push seed
    emit x
