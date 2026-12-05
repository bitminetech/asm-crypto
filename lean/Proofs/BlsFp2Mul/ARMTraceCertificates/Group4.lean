import Proofs.BlsFp2Mul.ARMTraceChunks

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine sequential)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_20 :
    checkPublic (heldAt 20) (fragment 20) = true ∧
    checkStraightLine image 3200 (fragment 20) = true ∧
    finalPublic (heldAt 20) (fragment 20) = heldAt 21 ∧
    (fragment 20).all sequential = true ∧
    (fragment 20).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_21 :
    checkPublic (heldAt 21) (fragment 21) = true ∧
    checkStraightLine image 3360 (fragment 21) = true ∧
    finalPublic (heldAt 21) (fragment 21) = heldAt 22 ∧
    (fragment 21).all sequential = true ∧
    (fragment 21).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_22 :
    checkPublic (heldAt 22) (fragment 22) = true ∧
    checkStraightLine image 3520 (fragment 22) = true ∧
    finalPublic (heldAt 22) (fragment 22) = heldAt 23 ∧
    (fragment 22).all sequential = true ∧
    (fragment 22).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_23 :
    checkPublic (heldAt 23) (fragment 23) = true ∧
    checkStraightLine image 3680 (fragment 23) = true ∧
    finalPublic (heldAt 23) (fragment 23) = heldAt 24 ∧
    (fragment 23).all sequential = true ∧
    (fragment 23).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_24 :
    checkPublic (heldAt 24) (fragment 24) = true ∧
    checkStraightLine image 3840 (fragment 24) = true ∧
    finalPublic (heldAt 24) (fragment 24) = heldAt 25 ∧
    (fragment 24).all sequential = true ∧
    (fragment 24).length = 40 := by decide +kernel

end Crypto.BlsFp2Mul.ARM64
