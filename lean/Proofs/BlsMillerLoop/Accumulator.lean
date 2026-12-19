import Proofs.BlsMillerLoop.Row
import Proofs.BlsMiller.Representation
import Proofs.BlsFp12Mul.Memory
import Proofs.BlsFp12Mul.Values
import Proofs.BlsFp12MulLineStandard.Plan
import Reference.BlsFp12Square

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

open EthLib.Cryptography.Bls (Fp6)
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp6 readFp2)
open Crypto.BlsFp6Mul (toFp6 fromFp6)
open Crypto.BlsG2Double (pointValue)
open Crypto.BlsFp12Mul (element values toFp12 fromFp12 validated_output recovered_value decode_canonical)
open Crypto.BlsFp12MulLineStandard (Inputs canonicalInputs)

variable {m : Arm64.Memory} {a b : Word} {f : Fp12} {s : Step}

def Acc (m : Arm64.Memory) (a : Word) (f : Fp12) := values m a = fromFp12 f

def HasLine (m : Arm64.Memory) (b : Word) (s : Step) := pointValue m b = s.native.line

def lineField (s : Step) : Fp6 := ⟨s.c0,s.c2,s.c3⟩

theorem view_six (m : Arm64.Memory) (p : Word) :
    (readFp6 m p).values = pointValue m p := by
  unfold readFp6 BlsFp6Neg.gatherFp6 BlsFp6Neg.coefficientRegion
  simp only [BlsFp6Neg.Coefficients.values, pointValue]
  rw [show BlsFp6Neg.coefficientOffset 0 = 0#64 by rfl,BitVec.add_zero]
  rfl

theorem HasLine.value (h : HasLine m b s) : (readFp6 m b).values = fromFp6 (lineField s) :=
  (view_six m b).trans h

theorem Acc.low (h : Acc m a f) : (readFp6 m a).values = fromFp6 f.c0 := congrArg Prod.fst h
theorem Acc.high (h : Acc m a f) :
    (readFp6 m (a+288#64)).values = fromFp6 f.c1 := congrArg Prod.snd h

theorem Acc.canonical (h : Acc m a f) : BlsFp12Mul.isCanonical m a := by
  intro i
  fin_cases i
  · change (readFp6 m (a + 0#64)).canonical
    rw [BitVec.add_zero]
    exact validated_output _ _ h.low
  · exact validated_output _ _ h.high

theorem recover {v : BlsFp6Neg.Coefficients} {x : Fp6} (h : v.values = fromFp6 x) :
    toFp6 v.bytes = x := recovered_value _ (validated_output _ _ h) _ h

theorem Acc.decode (h : Acc m a f) : toFp12 (element m a) = f := by
  simp only [element,toFp12,recover h.low,recover h.high]

theorem Acc.square (h : Acc m a f) :
    BlsFp12Square.reference (element m a) = fromFp12 f.square := by
  rw [BlsFp12Square.reference,h.decode]

def inputBase (a b : Word) (i : Fin 3) : Word :=
  match i.val with | 0 => a | 1 => a + 288#64 | _ => b

def operands (m : Arm64.Memory) (a b : Word) : Inputs :=
  fun i => (readFp6 m (inputBase a b i)).bytes

theorem Acc.operands_valid (h : Acc m a f) (l : HasLine m b s) :
    canonicalInputs (operands m a b) := by
  intro i
  apply (decode_canonical _).mpr
  fin_cases i
  · exact validated_output _ _ h.low
  · exact validated_output _ _ h.high
  · exact validated_output _ _ l.value

theorem Acc.mul_line (h : Acc m a f) (l : HasLine m b s) :
    BlsFp12MulLineStandard.reference (operands m a b) = fromFp12 (f * s.line) := by
  unfold BlsFp12MulLineStandard.reference
  change fromFp12 (Fp12.mul (toFp12 (element m a))
    (BlsFp12MulLineStandard.sparse (toFp6 (readFp6 m b).bytes))) = _
  rw [h.decode,recover l.value]
  rfl

#print axioms view_six
#print axioms HasLine.value
#print axioms Acc.low
#print axioms Acc.high
#print axioms Acc.canonical
#print axioms recover
#print axioms Acc.decode
#print axioms Acc.square
#print axioms Acc.operands_valid
#print axioms Acc.mul_line

end Crypto.BlsMillerLoop
