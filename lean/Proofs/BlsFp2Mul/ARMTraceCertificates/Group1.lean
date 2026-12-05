import Proofs.BlsFp2Mul.ARMTraceChunks

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine sequential)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_5 :
    checkPublic (heldAt 5) (fragment 5) = true ∧
    checkStraightLine image 800 (fragment 5) = true ∧
    finalPublic (heldAt 5) (fragment 5) = heldAt 6 ∧
    (fragment 5).all sequential = true ∧
    (fragment 5).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_6 :
    checkPublic (heldAt 6) (fragment 6) = true ∧
    checkStraightLine image 960 (fragment 6) = true ∧
    finalPublic (heldAt 6) (fragment 6) = heldAt 7 ∧
    (fragment 6).all sequential = true ∧
    (fragment 6).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_7 :
    checkPublic (heldAt 7) (fragment 7) = true ∧
    checkStraightLine image 1120 (fragment 7) = true ∧
    finalPublic (heldAt 7) (fragment 7) = heldAt 8 ∧
    (fragment 7).all sequential = true ∧
    (fragment 7).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_8 :
    checkPublic (heldAt 8) (fragment 8) = true ∧
    checkStraightLine image 1280 (fragment 8) = true ∧
    finalPublic (heldAt 8) (fragment 8) = heldAt 9 ∧
    (fragment 8).all sequential = true ∧
    (fragment 8).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_9 :
    checkPublic (heldAt 9) (fragment 9) = true ∧
    checkStraightLine image 1440 (fragment 9) = true ∧
    finalPublic (heldAt 9) (fragment 9) = heldAt 10 ∧
    (fragment 9).all sequential = true ∧
    (fragment 9).length = 40 := by decide +kernel

end Crypto.BlsFp2Mul.ARM64
