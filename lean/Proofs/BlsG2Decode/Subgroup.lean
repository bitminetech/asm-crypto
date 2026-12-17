import Proofs.BlsG2Decode.Reference
import Proofs.BlsG2Uncompress.Curve
import Proofs.BlsG2InSubgroup.Curve

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace Crypto.BlsG2Decode

open BlsG2Uncompress (Input output_onCurve)
open BlsG2Double (decode)
open BlsG2InSubgroup (test reference_agrees)

/-- Every input to the native subgroup test is on the twist, including infinity. -/
theorem native_reference (b : Input) :
    reference b = (BlsG2Uncompress.reference b).filter (fun p => test (decode p)) := by
  rw [reference_compose]
  cases parsed : BlsG2Uncompress.reference b with
  | none => rfl
  | some p =>
    simp only [Option.filter_some, reference_agrees _ (output_onCurve parsed)]

#print axioms native_reference
end Crypto.BlsG2Decode
