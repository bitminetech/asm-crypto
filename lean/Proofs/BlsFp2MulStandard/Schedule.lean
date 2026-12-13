import Proofs.BlsFp2MulStandard.CallSites
import Proofs.BlsFp2MulStandard.EthLibAdapter

namespace Crypto.BlsFp2MulStandard

open Crypto.BlsFp2Mul (add subtract multiply_bound add_bound subtract_bound product_coefficients)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (ofLE)

def Operation.compute : Operation → Nat → Nat → Nat
  | .add => Crypto.BlsFp2Mul.add
  | .subtract => Crypto.BlsFp2Mul.subtract
  | .multiply => referenceValue

abbrev Values := Slot → Nat

abbrev Evaluate := Operation → Nat → Nat → Nat

def arithmeticStep (eval : Evaluate) (v : Values) (s : Site) : Values := fun p =>
  if p = s.arguments.result then eval s.op (v s.arguments.left) (v s.arguments.right)
  else v p

def arithmeticResult (v : Values) : Nat × Nat :=
  let out := sites.foldl (arithmeticStep Operation.compute) v
  (out (.result 0), out (.result 48))

private theorem arithmeticReal (eval : Evaluate) (v : Values) :
    (sites.foldl (arithmeticStep eval) v) (.result 0) =
      eval .subtract (eval .multiply (v (.left 0)) (v (.right 0)))
        (eval .multiply (v (.left 48)) (v (.right 48))) := rfl

private theorem arithmeticImag (eval : Evaluate) (v : Values) :
    (sites.foldl (arithmeticStep eval) v) (.result 48) =
      eval .subtract
        (eval .subtract
          (eval .multiply (eval .add (v (.left 0)) (v (.left 48))) (eval .add (v (.right 0)) (v (.right 48))))
          (eval .multiply (v (.left 0)) (v (.right 0))))
        (eval .multiply (v (.left 48)) (v (.right 48))) := rfl

theorem arithmeticResult_eq (v : Values) :
    arithmeticResult v =
      (subtract (referenceValue (v (.left 0)) (v (.right 0)))
        (referenceValue (v (.left 48)) (v (.right 48))),
      add (referenceValue (v (.left 0)) (v (.right 48)))
        (referenceValue (v (.left 48)) (v (.right 0)))) := by
  exact Prod.ext (arithmeticReal Operation.compute v)
    ((arithmeticImag Operation.compute v).trans (product_coefficients (v (.left 0)) (v (.left 48)) (v (.right 0)) (v (.right 48))))

theorem arithmeticResult_independent (v w : Values)
    (leftReal : v (.left 0) = w (.left 0)) (leftImag : v (.left 48) = w (.left 48))
    (rightReal : v (.right 0) = w (.right 0)) (rightImag : v (.right 48) = w (.right 48)) :
    arithmeticResult v = arithmeticResult w := by
  rw [arithmeticResult_eq, arithmeticResult_eq, leftReal, leftImag, rightReal, rightImag]

theorem arithmeticResult_ethlib (v : Values) (a b : Crypto.BlsFp2Add.Element)
    (leftReal : v (.left 0) = ofLE a.c0) (leftImag : v (.left 48) = ofLE a.c1)
    (rightReal : v (.right 0) = ofLE b.c0) (rightImag : v (.right 48) = ofLE b.c1)
    (a0 : ofLE a.c0 < modulus) (a1 : ofLE a.c1 < modulus)
    (b0 : ofLE b.c0 < modulus) (b1 : ofLE b.c1 < modulus) :
    arithmeticResult v = ethlibReference a b := by
  rw [arithmeticResult_eq, ethlib_agreement a b a0 a1 b0 b1, leftReal, leftImag, rightReal, rightImag]
  rfl

#print axioms arithmeticResult_ethlib
#print axioms arithmeticResult_independent

end Crypto.BlsFp2MulStandard
