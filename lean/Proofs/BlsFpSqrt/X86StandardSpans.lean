import Proofs.BlsFpSqrt.X86StandardFragments
import Proofs.BlsFpSqrt.X86Return
namespace Crypto.BlsFpSqrt.X86_64.Standard
open X86
open Crypto.BlsFpSqrt.X86_64 (compareSetup repetitions compareTest reject copySetup finish)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 10000000 in
theorem spans_checked (fast : Bool) :
    checkedFragment fast 0 entry = true ∧ checkedFragment fast 39 squareArguments = true ∧
    checkedFragment fast 57 (compareSetup ++ (repetitions 6 ++ [compareTest, reject])) = true ∧
    checkedFragment fast 175 ((copySetup ++ Crypto.BlsG1Neg.X86_64.copySequence 6) ++ finish 0) = true ∧
    checkedFragment fast 286 (finish 10) = true := by
  cases fast <;> decide +kernel
end Crypto.BlsFpSqrt.X86_64.Standard
