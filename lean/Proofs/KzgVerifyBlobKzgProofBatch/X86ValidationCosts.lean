import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationExit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)



noncomputable def pointCost (adx : Bool) := Crypto.KzgValidateG1.X86_64.instructionBound adx
def parseCost := 512 * 4096 + 22
noncomputable def evalCost (adx : Bool) := Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages.evalLimit adx

variable {p : Placement} {base : Address} {s u : Cpu} {adx : Bool} {auth : Authority}

theorem pointBound {r : PointRow} {args body} (h : Validate.Stage r p base adx auth s args body u) :
    args.length ≤ 7 ∧ body.length ≤ pointCost adx := by
  cases h with
  | call start valid input scratch run =>
    refine ⟨?_,run.bounded⟩
    rw [run.events]
    cases r.proof
    · exact (by decide : 5 ≤ 7)
    · exact (by decide : 6 ≤ 7)

theorem parserBound {r : BlobRow} {args body} (h : Parse.Stage r p base adx auth s args body u) :
    args.length ≤ 6 ∧ body.length ≤ parseCost := by
  refine ⟨?_,h.parser.bounded⟩
  rw [h.events]
  exact (by decide : 6 ≤ 6)

theorem prepBound (eval : Bool) (p : Placement) (base : Address) (s : Cpu) :
    (Calculate.prepareLog eval p base s).length ≤ 13 := by
  cases eval
  · exact (by decide : 12 ≤ 13)
  · exact (by decide : 10 ≤ 13)

theorem gateBound (k : Check) (base : Address) (s : Cpu) :
    (Reject.passLog k base s).length ≤ 2 := by
  cases k <;> exact (by decide : 2 ≤ 2)

#print axioms pointBound
#print axioms parserBound
#print axioms prepBound
#print axioms gateBound
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
