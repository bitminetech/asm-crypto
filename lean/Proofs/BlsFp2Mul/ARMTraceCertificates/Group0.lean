import Proofs.BlsFp2Mul.ARMTraceChunks

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine sequential)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_0 :
    checkPublic (heldAt 0) (fragment 0) = true ∧
    checkStraightLine image 0 (fragment 0) = true ∧
    finalPublic (heldAt 0) (fragment 0) = heldAt 1 ∧
    (fragment 0).all sequential = true ∧
    (fragment 0).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_1 :
    checkPublic (heldAt 1) (fragment 1) = true ∧
    checkStraightLine image 160 (fragment 1) = true ∧
    finalPublic (heldAt 1) (fragment 1) = heldAt 2 ∧
    (fragment 1).all sequential = true ∧
    (fragment 1).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_2 :
    checkPublic (heldAt 2) (fragment 2) = true ∧
    checkStraightLine image 320 (fragment 2) = true ∧
    finalPublic (heldAt 2) (fragment 2) = heldAt 3 ∧
    (fragment 2).all sequential = true ∧
    (fragment 2).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_3 :
    checkPublic (heldAt 3) (fragment 3) = true ∧
    checkStraightLine image 480 (fragment 3) = true ∧
    finalPublic (heldAt 3) (fragment 3) = heldAt 4 ∧
    (fragment 3).all sequential = true ∧
    (fragment 3).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_4 :
    checkPublic (heldAt 4) (fragment 4) = true ∧
    checkStraightLine image 640 (fragment 4) = true ∧
    finalPublic (heldAt 4) (fragment 4) = heldAt 5 ∧
    (fragment 4).all sequential = true ∧
    (fragment 4).length = 40 := by decide +kernel

end Crypto.BlsFp2Mul.ARM64
