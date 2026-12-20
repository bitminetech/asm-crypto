import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationExit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)



noncomputable def pointCost := Crypto.KzgValidateG1.ARM64.instructionBound
def parseCost := 276 * 4096 + 21
noncomputable def evalCost := Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages.evalLimit

variable {p : Placement} {base : Address} {s u : State}

theorem pointBound {r : PointRow} {args body} (h : Validate.Stage r p base s args body u) :
    args.length ≤ 7 ∧ body.length ≤ pointCost := by
  cases h with
  | call start run =>
    refine ⟨?_,run.bounded⟩
    rw [run.events]
    exact (by decide : 6 ≤ 7)

theorem parserBound {r : BlobRow} {args body} (h : Parse.Stage r p base s args body u) :
    args.length ≤ 6 ∧ body.length ≤ parseCost := by
  refine ⟨?_,h.parser.bounded⟩
  rw [h.events]
  exact (by decide : 4 ≤ 6)

theorem prepBound (eval : Bool) (p : Placement) (base : Address) (s : State) :
    (Calculate.prepareLog eval p base s).length ≤ 13 := by
  cases eval
  · exact (by decide : 9 ≤ 13)
  · exact (by decide : 9 ≤ 13)

theorem gateBound (k : Check) (base : Address) (s : State) :
    (Reject.passLog k base s).length ≤ 2 := by
  cases k <;> exact (by decide : 1 ≤ 2)

#print axioms pointBound
#print axioms parserBound
#print axioms prepBound
#print axioms gateBound
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
