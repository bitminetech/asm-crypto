import Proofs.BlsG2Decode.Decision
import Proofs.BlsG2Mul.Memory

set_option autoImplicit false

namespace Crypto.BlsG2Decode

open BlsG2Double (readPoint decode)
open BlsG2Mul (Canonical Holds)
open BlsG2Uncompress (Input)
open BlsG2Neg (Point)
open BlsG2InSubgroup (bit test)
open Crypto.Baseline (Address)

variable {m : Arm64.Memory} {addr : Address} {b : Input} {point : Point}

/-- The predicate reads the parsed Montgomery coordinates. Its input
    invariant follows from a successful parse even for the point at infinity. -/
theorem parser_holds (parsed : BlsG2Uncompress.reference b = some point)
    (written : readPoint m addr = point) : Holds m addr (decode point) := by
  exact (BlsG2Double.point_value m addr).trans (by
    rw [written]
    exact (BlsG2Double.decode_coordinates point (parsed_valid parsed).1).symm)

theorem parser_canonical (parsed : BlsG2Uncompress.reference b = some point)
    (written : readPoint m addr = point) : Canonical m addr :=
  (parser_holds parsed written).canonical

theorem predicate_result (parsed : BlsG2Uncompress.reference b = some point)
    (written : readPoint m addr = point) {w : BitVec 64}
    (returned : w = bit (test (decode (readPoint m addr)))) :
    reference b = (if w = 0#64 then none else some point) ∧
      status b = (if w = 0#64 then 10#64 else 0#64) := by
  rw [written] at returned
  exact decide_flag parsed returned

#print axioms parser_holds
#print axioms parser_canonical
#print axioms predicate_result

end Crypto.BlsG2Decode
