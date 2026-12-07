import Proofs.BlsPsi.ARMSelectionStage
import Proofs.BlsPsi.ARMThroughCoordinates

namespace Crypto.BlsPsi

open Crypto.Baseline
open Crypto.BlsPsi2 (readCoordinate readState readPoint atInfinity coordinateArea coordinate_valid coordinate_inside montgomeryOne)
open Crypto.BlsFp6MulV (representative)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords)

theorem coordinate_agree {m n : Arm64.Memory} {p : Address} (v : (BlsFp6Neg.fp2Region p).Valid)
    (agree : ∀ a, (BlsFp6Neg.fp2Region p).Contains a → m.cells a = n.cells a) :
    readCoordinate m p = readCoordinate n p :=
  congrArg BlsFp2Add.Coefficients.values (BlsFp6Neg.fp2_bytes_agree _ _ v agree)

theorem point_agree {m n : Arm64.Memory} {p : Address} (v : (BlsPsi2.stateArea p).Valid)
    (agree : ∀ a, (BlsPsi2.stateArea p).Contains a → m.cells a = n.cells a) :
    readState m p = readState n p := by
  have eq (i : Fin 3) :
      readCoordinate m (coordinateArea p i).base = readCoordinate n (coordinateArea p i).base :=
    coordinate_agree (coordinate_valid v i) (fun a h => agree a (coordinate_inside v i a h))
  exact congrArg₂ Prod.mk (eq 0) (congrArg₂ Prod.mk (eq 1) (eq 2))

theorem point_representatives (m : Arm64.Memory) (p : Address) :
    let point := readPoint m p
    readState m p = (representative point.x,representative point.y,representative point.z) := by
  have coeff (a : BlsFp2Add.Coefficients) : a.values = representative a.bytes := by
    unfold BlsFp2Add.Coefficients.values BlsFp2Add.Coefficients.bytes representative
    rw [ofLE_words,ofLE_words]
  change readState m p = _
  exact congrArg₂ Prod.mk (coeff (BlsFp6Neg.readFp2 m (coordinateArea p 0).base))
    (congrArg₂ Prod.mk (coeff (BlsFp6Neg.readFp2 m (coordinateArea p 1).base))
      (coeff (BlsFp6Neg.readFp2 m (coordinateArea p 2).base)))

theorem selection_value {original current : Arm64.Memory} {p candidate dst : Address}
    (v : (BlsPsi2.stateArea p).Valid) (canonical : BlsG2Neg.Valid (readPoint original p))
    (inputPreserved : ∀ a, (BlsPsi2.stateArea p).Contains a → current.cells a = original.cells a)
    (x : readCoordinate current (coordinateArea candidate 0).base = ARM64.candidateTarget false (readPoint original p))
    (y : readCoordinate current (coordinateArea candidate 1).base = ARM64.candidateTarget true (readPoint original p))
    (z : readCoordinate current (coordinateArea candidate 2).base = (montgomeryOne,0)) :
    let chosen := if !(atInfinity (readPoint original p)) then candidate else p
    readState (writeWords current dst (fun i => current.read64 (chosen+BitVec.ofNat 64 (8 * i))) 36) dst =
      reference (readPoint original p) := by
  let q := readPoint original p
  let chosen := if !(atInfinity q) then candidate else p
  change readState (copyWords current dst chosen 36) dst = _
  rw [ARM64.copy_result_state,← plan_eq_reference q canonical]
  cases infinity : atInfinity q
  · have selected : chosen = candidate := by simp [chosen,infinity]
    rw [selected,readState,x,y,z]
    simp only [plan,infinity,Bool.false_eq_true,if_false,
      ARM64.candidateTarget,ARM64.affineTarget,ARM64.constantValue,if_true]
    rfl

  · have selected : chosen = p := by simp [chosen,infinity]
    rw [selected,point_agree v inputPreserved,point_representatives]
    have zero : representative q.z = (0,0) := by
      unfold atInfinity at infinity
      exact beq_iff_eq.mp infinity
    simp only [plan,infinity,if_true]
    rw [show representative (readPoint original p).z = (0,0) from zero]

end Crypto.BlsPsi
