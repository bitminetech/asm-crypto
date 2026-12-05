import Proofs.BlsFp2Mul.ARMTraceChunks

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine sequential)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_10 :
    checkPublic (heldAt 10) (fragment 10) = true ∧
    checkStraightLine image 1600 (fragment 10) = true ∧
    finalPublic (heldAt 10) (fragment 10) = heldAt 11 ∧
    (fragment 10).all sequential = true ∧
    (fragment 10).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_11 :
    checkPublic (heldAt 11) (fragment 11) = true ∧
    checkStraightLine image 1760 (fragment 11) = true ∧
    finalPublic (heldAt 11) (fragment 11) = heldAt 12 ∧
    (fragment 11).all sequential = true ∧
    (fragment 11).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_12 :
    checkPublic (heldAt 12) (fragment 12) = true ∧
    checkStraightLine image 1920 (fragment 12) = true ∧
    finalPublic (heldAt 12) (fragment 12) = heldAt 13 ∧
    (fragment 12).all sequential = true ∧
    (fragment 12).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_13 :
    checkPublic (heldAt 13) (fragment 13) = true ∧
    checkStraightLine image 2080 (fragment 13) = true ∧
    finalPublic (heldAt 13) (fragment 13) = heldAt 14 ∧
    (fragment 13).all sequential = true ∧
    (fragment 13).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_14 :
    checkPublic (heldAt 14) (fragment 14) = true ∧
    checkStraightLine image 2240 (fragment 14) = true ∧
    finalPublic (heldAt 14) (fragment 14) = heldAt 15 ∧
    (fragment 14).all sequential = true ∧
    (fragment 14).length = 40 := by decide +kernel

end Crypto.BlsFp2Mul.ARM64
