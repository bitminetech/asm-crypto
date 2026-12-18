import Reference.BlsG2Double
import Reference.BlsFp12MulLine
import EthLib.Cryptography.Bls.Pairing

set_option autoImplicit false
namespace Crypto.BlsMiller

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 lineValue)
open EthLib.Base.ByteOrder (ofLE)
open BlsFp6Mul (toFp toFp2 fromFp2)
open BlsG2Double (Pair Coordinates coordinates representative)

/-- Affine native arguments carry no Jacobian denominator. -/
structure G1Xy where
  x : BlsFpNeg.FieldElement
  y : BlsFpNeg.FieldElement

structure G2Xy where
  x : BlsFp2Add.Element
  y : BlsFp2Add.Element

def G1Xy.decode (p : G1Xy) : Fp × Fp := (toFp (ofLE p.x), toFp (ofLE p.y))

def G2Xy.decode (q : G2Xy) : Fp2 × Fp2 := (toFp2 (representative q.x), toFp2 (representative q.y))

structure Step where
  c0 : Fp2
  c2 : Fp2
  c3 : Fp2
  next : G2

def Step.line (s : Step) : Fp12 := lineValue s.c0 s.c2 s.c3

def Step.apply (s : Step) (f : Fp12) : G2 × Fp12 :=
  (s.next, f.mulLine s.c0 s.c2 s.c3)

structure Result where
  line : Pair × Pair × Pair
  point : Coordinates

def Step.native (s : Step) : Result :=
  ⟨(fromFp2 s.c0, fromFp2 s.c2, fromFp2 s.c3), coordinates s.next⟩

end Crypto.BlsMiller
