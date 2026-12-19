import Proofs.BlsPairingCheck.Probe
import Proofs.BlsG1Add.Predicates

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp6Neg (readFp6 readFp2 gatherFp6 coefficientRegion)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)
open Crypto.BlsG1Add (equality_reduce xorWords)

def differences (m : Arm64.Memory) (a b : Word) : Nat → Word
  | 0 => 0#64
  | j+1 => differences m a b j ||| (m.read64 (word a j) ^^^ m.read64 (word b j))

theorem differences_six (m : Arm64.Memory) (a b : Word) :
    (differences m a b 6 == 0#64) = ((readWords m a).value == (readWords m b).value) := by
  rw [← equality_reduce]
  simp [differences,readWords,word,xorWords,Words.orReduce]

set_option exponentiation.threshold 512 in
theorem first_and_rest (m : Arm64.Memory) (a : Word) :
    values m a = oneValue ↔
      (readWords m a).value = 2^384 % modulus ∧ reduceWords m (a+48#64) 66 = 0#64 := by
  have field (b : Word) : (readWords m b).value = 0 ↔ (readWords m b).orReduce = 0#64 :=
    (BlsG2Double.zero_reduce _).symm
  simp only [values,oneValue,readFp6,gatherFp6,readFp2,BlsFp6Neg.Coefficients.values,
    BlsFp2Add.Coefficients.values,Prod.mk.injEq,field]
  simp [coefficientRegion,BlsFp6Neg.coefficientOffset,reduceWords,word,Words.orReduce,readWords,BitVec.add_assoc,
    BitVec.or_eq_zero_iff,and_assoc]

def firstMatches (m : Arm64.Memory) (a b : Word) := differences m a b 6 == 0#64

theorem compare_one (l : Layout) (i : Nat) (m : Arm64.Memory) (b : Word)
    (pool : (readWords m b).value = 2^384 % modulus) :
    (firstMatches m l.temp b && Probe.tail.result l i m) = true ↔ values m l.temp = oneValue := by
  rw [first_and_rest,firstMatches,differences_six,pool,Bool.and_eq_true,beq_iff_eq,
    Probe.result,beq_iff_eq,Probe.words,Probe.base,Layout.temp,BitVec.add_assoc]
  rfl

#print axioms differences_six
#print axioms first_and_rest
#print axioms compare_one

end Crypto.BlsPairingCheck
