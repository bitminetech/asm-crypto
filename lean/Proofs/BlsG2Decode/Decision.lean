import Proofs.BlsG2Decode.Subgroup
import Proofs.BlsG2InSubgroup.Flag

set_option autoImplicit false

namespace Crypto.BlsG2Decode

open BlsG2Uncompress (Input)
open BlsG2Neg (Point)
open BlsG2InSubgroup (bit test)
open BlsG2Double (decode)

variable {b : Input} {p : Point} {w : BitVec 64}

/-- The parser failure branch needs no assumption on the predicate slot. -/
theorem reject_parser (rejected : BlsG2Uncompress.reference b = none) :
    reference b = none ∧ status b = 10#64 := by
  simp [status, native_reference, rejected]

theorem parsed_valid (parsed : BlsG2Uncompress.reference b = some p) :
    BlsG2Neg.Valid p ∧ BlsG2Double.onCurve (decode p) := by
  exact ⟨BlsG2Uncompress.output_valid parsed, BlsG2Uncompress.output_onCurve parsed⟩

theorem decide_flag (parsed : BlsG2Uncompress.reference b = some p)
    (flag : w = bit (test (decode p))) :
    (reference b = if w = 0#64 then none else some p) ∧
    status b = (if w = 0#64 then 10#64 else 0#64) := by
  cases h : test (decode p) <;> simp [status, native_reference, parsed, flag, h, bit]

theorem reject_flag (parsed : BlsG2Uncompress.reference b = some p)
    (flag : w = bit (test (decode p))) (zero : w = 0#64) :
    reference b = none ∧ status b = 10#64 := by
  simpa only [if_pos zero] using decide_flag parsed flag

theorem accept_flag (parsed : BlsG2Uncompress.reference b = some p)
    (flag : w = bit (test (decode p))) (nonzero : w ≠ 0#64) :
    reference b = some p ∧ status b = 0#64 := by
  simpa only [if_neg nonzero] using decide_flag parsed flag

#print axioms reject_parser
#print axioms parsed_valid
#print axioms decide_flag
#print axioms reject_flag
#print axioms accept_flag

end Crypto.BlsG2Decode
