import Proofs.BlsPsi.ARMNormalizedCandidate
import Proofs.BlsPsi.ARMSelectionStage
import Proofs.BlsPsi.ARMFinish

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsPsi2 (readCoordinate readState atInfinity coordinate_valid coordinate_inside coordinateArea)
open Crypto.BlsFp12Conjugate (copyWords copied_outside)
open Crypto.BlsPsi2.ARM64 (PlatformFrame keepX18)
open Crypto.BlsFpNeg (ofLE_words)

private theorem agreed_state {m n : Arm64.Memory} {p : Address} (valid : (BlsPsi2.stateArea p).Valid)
    (same : ∀ b, (BlsPsi2.stateArea p).Contains b → m.cells b = n.cells b) :
    readState m p = readState n p := by
  have eq (i : Fin 3) :
      readCoordinate m (coordinateArea p i).base = readCoordinate n (coordinateArea p i).base := by
    apply congrArg BlsFp2Add.Coefficients.values
    apply BlsFp6Neg.fp2_bytes_agree _ _ (coordinate_valid valid i)
    exact fun b h => same b (coordinate_inside valid i b h)
  exact congrArg₂ Prod.mk (eq 0) (congrArg₂ Prod.mk (eq 1) (eq 2))

private theorem input_representatives (m : Arm64.Memory) (p : Address) :
    let point := BlsPsi2.readPoint m p
    readState m p = (BlsFp6MulV.representative point.x,BlsFp6MulV.representative point.y,BlsFp6MulV.representative point.z) := by
  have coeff (a : BlsFp2Add.Coefficients) :
      a.values = BlsFp6MulV.representative a.bytes := by
    unfold BlsFp2Add.Coefficients.values BlsFp2Add.Coefficients.bytes BlsFp6MulV.representative
    rw [ofLE_words,ofLE_words]
  change readState m p = _
  exact congrArg₂ Prod.mk (coeff (BlsFp6Neg.readFp2 m (coordinateArea p 0).base))
    (congrArg₂ Prod.mk (coeff (BlsFp6Neg.readFp2 m (coordinateArea p 1).base))
      (coeff (BlsFp6Neg.readFp2 m (coordinateArea p 2).base)))

theorem choose_candidate {base : Address} {c : Invocation base} {s : State} (ready : CandidateReady c s) :
    readState s.mem (if !(atInfinity (originalPoint c.cpu)) then s.sp else (pointArea c.cpu).base) =
      reference (originalPoint c.cpu) := by
  have canon : BlsG2Neg.Valid (originalPoint c.cpu) := c.canonical
  rw [← plan_eq_reference (originalPoint c.cpu) canon]
  cases hz : atInfinity (originalPoint c.cpu)
  · simp only [hz,Bool.not_false,if_true,plan,if_false]
    exact ready.candidate
  · simp only [hz,Bool.not_true,Bool.false_eq_true,if_false,plan,if_true]
    have original : readState s.mem (pointArea c.cpu).base = readState c.cpu.mem (pointArea c.cpu).base :=
      agreed_state c.pointValid (fun p h => ready.outside p (fun stack => c.stackPoint p ⟨stack,h⟩))
    rw [original,input_representatives]
    have z : BlsFp6MulV.representative (originalPoint c.cpu).z = (0,0) := by
      unfold atInfinity at hz
      exact beq_iff_eq.mp hz
    rw [show BlsPsi2.readPoint c.cpu.mem (pointArea c.cpu).base = originalPoint c.cpu from rfl,z]

end Crypto.BlsPsi.ARM64
