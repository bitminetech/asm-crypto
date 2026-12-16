import Proofs.BlsClearCofactor.Curve
import Proofs.BlsG2MulNegX.Memory
import Proofs.BlsPsi2.Layout

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

namespace Crypto.BlsClearCofactor

open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp Fp2 G1 G2 blsX)
open EthLib.Cryptography.Bls.HashToCurve (c1Psi c2Psi c1Psi2 psi psi2 mulNegX clearCofactor)
open Crypto.BlsG2Mul (Valid toPoint twist two_ne)
open Crypto.BlsG2MulNegX (positive negative)

open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (readPoint pointValue decode coordinates)
open Crypto.BlsG2Mul (Holds)

variable {m n : Arm64.Memory} {p dst : Word} {q : G2}

theorem read_point (m : Arm64.Memory) (p : Word) : BlsPsi2.readPoint m p = readPoint m p := by
  change (⟨(BlsFp6Neg.readFp2 m (p+0#64)).bytes, (BlsFp6Neg.readFp2 m (p+96#64)).bytes,
    (BlsFp6Neg.readFp2 m (p+192#64)).bytes⟩ : BlsG2Neg.Point) = _
  rw [BitVec.add_zero];rfl

theorem read_state (m : Arm64.Memory) (p : Word) : BlsPsi2.readState m p = pointValue m p := by
  change ((BlsFp6Neg.readFp2 m (p+0#64)).values, (BlsFp6Neg.readFp2 m (p+96#64)).values,
    (BlsFp6Neg.readFp2 m (p+192#64)).values) = _
  rw [BitVec.add_zero];rfl

theorem psi_output (h : Holds m p q)
    (r : BlsPsi2.readState n dst = BlsPsi.reference (BlsPsi2.readPoint m p)) : Holds n dst (psi q) := by
  rw [read_state,read_point] at r
  change pointValue n dst = coordinates (psi (decode (readPoint m p))) at r
  rw [h.decode_eq] at r
  exact r

theorem psi2_output (h : Holds m p q)
    (r : BlsPsi2.readState n p = BlsPsi2.reference (BlsPsi2.readPoint m p)) : Holds n p (psi2 q) := by
  rw [read_state,read_point] at r
  change pointValue n p = coordinates (psi2 (decode (readPoint m p))) at r
  rw [h.decode_eq] at r
  exact r

theorem result_agrees (h : Holds n dst (reference q)) (curve : BlsG2Double.onCurve q) :
    agrees q (decode (readPoint n dst)) := by
  rw [h.decode_eq]
  exact reference_agrees _ curve

#print axioms psi_output
#print axioms psi2_output
#print axioms result_agrees
end Crypto.BlsClearCofactor
