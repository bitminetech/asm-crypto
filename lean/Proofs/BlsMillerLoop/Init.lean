import Proofs.BlsMillerLoop.Point
import Proofs.BlsMiller.Copy
import Proofs.BlsFp12Frobenius.Table

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

open Crypto.Poly1305 (Word)
open Crypto.BlsMiller (readQ readP Copied)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsG2Double (coordinates pointValue coordinate_roundtrip bytes_value)
open Crypto.BlsFp6Mul (fromFp2)
open Crypto.BlsFp12Frobenius (onePair one_encoded)

variable {m n : Arm64.Memory} {p : Word} {x : Pair}

theorem Pair.Valid.initial (v : x.Valid) :
    coordinates (init x).point =
      (BlsG2Double.representative x.q.x, BlsG2Double.representative x.q.y, onePair) :=
  Prod.ext (coordinate_roundtrip x.q.x v.qx)
    (Prod.ext (coordinate_roundtrip x.q.y v.qy) one_encoded)

structure Seed (m n : Arm64.Memory) (p : Word) : Prop where
  kept : readPair n p = readPair m p
  xy : Copied m n p (p + 288#64) 24
  z : (readFp2 n (p + 480#64)).values = onePair

theorem Seed.position (h : Seed m n p) :
    pointValue n (p + 288#64) = (BlsG2Double.representative (readQ m p).x,
      BlsG2Double.representative (readQ m p).y, onePair) := by
  have y : readFp2 n (p + 288#64 + 96#64) = readFp2 m (p + 96#64) :=
    h.xy.coordinate 1 (by decide)
  have z : readFp2 n (p + 288#64 + 192#64) = readFp2 n (p + 480#64) := by
    rw [BitVec.add_assoc];rfl
  simp only [pointValue,readQ,bytes_value,h.xy.first (by decide),y,z,h.z]

theorem Seed.stored (h : Seed m n p) (v : (readPair m p).Valid) :
    Stored n p (init (readPair m p)) :=
  ⟨h.kept,v,h.position.trans v.initial.symm⟩

#print axioms Pair.Valid.initial
#print axioms Seed.position
#print axioms Seed.stored

end Crypto.BlsMillerLoop
