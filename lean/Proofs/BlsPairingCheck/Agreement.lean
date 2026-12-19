import Proofs.BlsPairingCheck.Unit

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp6 readFp2 gatherFp6 coefficientRegion coefficientOffset)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {l : Layout} {s t : Region} {m n : Arm64.Memory} {a b : Word} {answer : Bool}

theorem low_field (m : Arm64.Memory) (a : Word) :
    (values m a).1.1.1 = (readWords m a).value := by
  simp [values,readFp6,gatherFp6,readFp2,coefficientRegion,coefficientOffset,
    BlsFp6Neg.Coefficients.values,BlsFp2Add.Coefficients.values]

theorem UnitPool.same_first (h : UnitPool l s m a) (g : UnitPool l t n b)
    (same : values m l.temp = values n l.temp) :
    firstMatches m l.temp a = firstMatches n l.temp b := by
  have x := congrArg (fun v => v.1.1.1) same
  dsimp only at x
  rw [low_field,low_field] at x
  rw [firstMatches,firstMatches,differences_six,differences_six,x,h.value,g.value]

theorem UnitPool.matches (h : UnitPool l s m a) (i : Nat)
    (result : values m l.temp = oneValue ↔ answer = true) :
    (firstMatches m l.temp a && Probe.tail.result l i m) = answer :=
  Bool.eq_iff_iff.mpr ((compare_one l i m a h.value).trans result)

#print axioms low_field
#print axioms UnitPool.same_first
#print axioms UnitPool.matches

end Crypto.BlsPairingCheck
