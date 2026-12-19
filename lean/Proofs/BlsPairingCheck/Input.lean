import Proofs.BlsPairingCheck.Affine
import Proofs.BlsG1Double.Representation
import Proofs.BlsG1Double.FieldAdapter

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G1 G2 blsX millerLoop pairFactor pairingCheck finalExponentiation)

open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (fromFp fromFp2 fromFp_toFp)
open Crypto.BlsG2Double (zero_reduce bytes_value coordinate_roundtrip)
open EthLib.Base.ByteOrder (ofLE)

def readPair (m : Arm64.Memory) (a : Word) : Pair :=
  ⟨BlsG1Double.readPoint m a,BlsG2Double.readPoint m (a+144#64)⟩

def Pair.Valid (x : Pair) := BlsG1Neg.Valid x.p ∧ BlsG2Neg.Valid x.q

def leftZero (m : Arm64.Memory) (a : Word) :=
  (readWords m (a+96#64)).orReduce == 0#64

def rightZero (m : Arm64.Memory) (a : Word) :=
  let z := readFp2 m (a+336#64)
  (z.c0.orReduce ||| z.c1.orReduce) == 0#64

variable {m : Arm64.Memory} {a : Word} {x : Pair}

theorem infinity_p (h : BlsG1Neg.Valid x.p) :
    x.decode.1.isInfinity = (ofLE x.p.z == 0) := by
  change EthLib.Cryptography.FieldOps.isZero (BlsG1Affine.decode x.p).z = _
  rw [BlsG1Double.zero_predicate]
  simp only [BlsG1Affine.decode,fromFp_toFp,Nat.mod_eq_of_lt h.2.2]

theorem infinity_q (h : BlsG2Neg.Valid x.q) :
    x.decode.2.isInfinity = BlsG2Double.zeroPair (BlsG2Double.representative x.q.z) := by
  change EthLib.Cryptography.FieldOps.isZero (BlsG2Double.decode x.q).z = _
  rw [BlsG2Double.zero_predicate]
  simp only [BlsG2Double.decode,coordinate_roundtrip _ h.2.2]
  rfl

theorem left_flag (h : (readPair m a).Valid) :
    leftZero m a = (readPair m a).decode.1.isInfinity := by
  rw [infinity_p h.1]
  simp only [readPair,BlsG1Double.readPoint,BlsFpNeg.ofLE_words,leftZero]
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,show 0#64 = 0 by rfl,zero_reduce]

theorem right_flag (h : (readPair m a).Valid) :
    rightZero m a = (readPair m a).decode.2.isInfinity := by
  rw [infinity_q h.2]
  simp only [readPair,BlsG2Double.readPoint,BitVec.add_assoc,
    show 144#64 + 192#64 = 336#64 by rfl,bytes_value,rightZero,BlsG2Double.zero_components]
  rfl

theorem flags (h : (readPair m a).Valid) :
    (leftZero m a || rightZero m a) = (readPair m a).skip := by
  rw [left_flag h,right_flag h];rfl

#print axioms infinity_p
#print axioms infinity_q
#print axioms left_flag
#print axioms right_flag
#print axioms flags

end Crypto.BlsPairingCheck
