import Proofs.BlsAggregateKeys.Cursor
import Proofs.BlsAggregateKeys.Memory
import Proofs.BlsG1AddAffine.Representation

set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

namespace Crypto.BlsAggregateKeys

open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue point_value coordinates readPoint decode onCurve)
open Crypto.BlsFpNeg (modulus ofLE_words)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsG1AddAffine (Layout readAffine decodeAffine inputValue)
open Crypto.BlsG1Uncompress (encodePoint)
open Crypto.BlsG1Decode (decode_encode canonical)
open EthLib.Base.ByteOrder (toLE ofLE toLE_ofLE)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey BlsError)

theorem exact_point {m : Arm64.Memory} {a : Word} {p : G1 Fp}
    (value : pointValue m a = coordinates p) : readPoint m a = encodePoint p := by
  rw [point_value,coordinates] at value
  obtain ⟨x,y,z⟩ := Prod.mk.inj value |>.elim (fun a b => And.intro a (Prod.mk.inj b))
  have eq (b : Crypto.BlsFpNeg.FieldElement) (n : Nat) (h : ofLE b = n) :
      b = toLE 48 n := by rw [← h,toLE_ofLE]
  exact congr (congr (congrArg Crypto.BlsG1Neg.Point.mk (eq _ _ x)) (eq _ _ y)) (eq _ _ z)

theorem checked {k : BLSPubkey} {p : G1 Fp} (valid : G1.keyValidatePoint k = .ok p) :
    BlsKeyValidatePoint.reference k = some (encodePoint p) ∧ BlsKeyValidatePoint.status k = 0#64 := by
  rw [BlsKeyValidatePoint.status,BlsKeyValidatePoint.reference,valid]
  exact ⟨rfl,rfl⟩

theorem rejected {k : BLSPubkey} {e : BlsError} (bad : G1.keyValidatePoint k = .error e) :
    BlsKeyValidatePoint.reference k = none ∧ BlsKeyValidatePoint.status k = 5#64 := by
  rw [BlsKeyValidatePoint.status,BlsKeyValidatePoint.reference,bad]
  exact ⟨rfl,rfl⟩

theorem affine_of_point {m : Arm64.Memory} {a : Word} {p : G1 Fp}
    (point : readPoint m a = encodePoint p) : readAffine m a = xy p := by
  have h := congrArg (fun q : Crypto.BlsG1Neg.Point => BlsG1AddAffine.AffinePoint.mk q.x q.y) point
  exact h

structure Operands (l : Layout) (m : Arm64.Memory) (acc : G1 Fp) (k : BLSPubkey) (p : G1 Fp) : Prop where
  curve : onCurve acc
  key : G1.keyValidatePoint k = .ok p
  first : pointValue m l.first = coordinates acc
  second : readAffine m l.second = xy p

namespace Operands
variable {l : Layout} {m : Arm64.Memory} {acc : G1 Fp} {k : BLSPubkey} {p : G1 Fp}

theorem curves (h : Operands l m acc k p) :
    onCurve (decode (readPoint m l.first)) ∧ onCurve (decodeAffine (readAffine m l.second)) := by
  rw [exact_point h.first,decode_encode,h.second,checked_affine k p h.key]
  exact ⟨h.curve,(valid_point k p h.key).1⟩

theorem sum (h : Operands l m acc k p) :
    BlsG1AddAffine.reference (readPoint m l.first) (readAffine m l.second) = coordinates (G1.add acc p) := by
  rw [exact_point h.first,h.second,mixed acc k p h.key]

theorem bounded (h : Operands l m acc k p) :
    ∀ second i, inputValue l m second i < modulus := by
  have first := canonical acc
  have second := canonical p
  rw [← exact_point h.first] at first
  have a : ofLE (readAffine m l.second).x < modulus ∧ ofLE (readAffine m l.second).y < modulus := by
    rw [h.second]
    exact ⟨second.1,second.2.1⟩
  change ofLE (readPoint m l.first).x < modulus ∧ ofLE (readPoint m l.first).y < modulus ∧
    ofLE (readPoint m l.first).z < modulus at first
  simp only [readAffine,readPoint,ofLE_words] at first a
  intro side i
  cases side
  · change Fin 3 at i
    fin_cases i
    · change fieldValue m (l.first + 0#64) < modulus;rw [BitVec.add_zero];exact first.1
    · exact first.2.1
    · exact first.2.2
  · change Fin 2 at i
    fin_cases i
    · change fieldValue m (l.second + 0#64) < modulus;rw [BitVec.add_zero];exact a.1
    · exact a.2

end Operands

end Crypto.BlsAggregateKeys
