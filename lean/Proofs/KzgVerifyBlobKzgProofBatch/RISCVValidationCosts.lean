import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationExit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)



noncomputable def pointCost := Crypto.KzgValidateG1.RISCV64.instructionBound
def parseCost := 2048 * 4096 + 36
noncomputable def evalCost := Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages.evalLimit

variable {p : Placement} {base : Address} {s u : CPU}

theorem pointBound {r : PointRow} {args body} (h : Validate.Stage r p base s args body u) :
    args.length ≤ 7 ∧ body.length ≤ pointCost := by
  cases h with
  | call start valid actual site inc live run =>
    refine ⟨?_,run.bounded⟩
    rw [run.events]
    exact (by decide : 7 ≤ 7)

theorem parserBound {r : BlobRow} {args body} (h : Parse.Stage r p base s args body u) :
    args.length ≤ 6 ∧ body.length ≤ parseCost := by
  refine ⟨?_,h.parser.bounded⟩
  rw [h.events]
  exact (by decide : 6 ≤ 6)

theorem prepBound (eval : Bool) (p : Placement) (base : Address) (s : CPU) :
    (Calculate.prepareLog eval p base s).length ≤ 13 := by
  cases eval
  · exact (by decide : 13 ≤ 13)
  · exact (by decide : 10 ≤ 13)

theorem gateBound (k : Check) (base : Address) (s : CPU) :
    (Reject.passLog k base s).length ≤ 2 := by
  cases k <;> exact (by decide : 1 ≤ 2)

#print axioms pointBound
#print axioms parserBound
#print axioms prepBound
#print axioms gateBound
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
