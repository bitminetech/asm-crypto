import Proofs.BlsFp2Mul.ARMTraceChunks

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine sequential)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_25 :
    checkPublic (heldAt 25) (fragment 25) = true ∧
    checkStraightLine image 4000 (fragment 25) = true ∧
    finalPublic (heldAt 25) (fragment 25) = heldAt 26 ∧
    (fragment 25).all sequential = true ∧
    (fragment 25).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_26 :
    checkPublic (heldAt 26) (fragment 26) = true ∧
    checkStraightLine image 4160 (fragment 26) = true ∧
    finalPublic (heldAt 26) (fragment 26) = heldAt 27 ∧
    (fragment 26).all sequential = true ∧
    (fragment 26).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_27 :
    checkPublic (heldAt 27) (fragment 27) = true ∧
    checkStraightLine image 4320 (fragment 27) = true ∧
    finalPublic (heldAt 27) (fragment 27) = heldAt 28 ∧
    (fragment 27).all sequential = true ∧
    (fragment 27).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_28 :
    checkPublic (heldAt 28) (fragment 28) = true ∧
    checkStraightLine image 4480 (fragment 28) = true ∧
    finalPublic (heldAt 28) (fragment 28) = heldAt 29 ∧
    (fragment 28).all sequential = true ∧
    (fragment 28).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_29 :
    checkPublic (heldAt 29) (fragment 29) = true ∧
    checkStraightLine image 4640 (fragment 29) = true := by decide +kernel

end Crypto.BlsFp2Mul.ARM64
