import Proofs.BlsFp2Mul.ARMTraceChunks

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine sequential)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_15 :
    checkPublic (heldAt 15) (fragment 15) = true ∧
    checkStraightLine image 2400 (fragment 15) = true ∧
    finalPublic (heldAt 15) (fragment 15) = heldAt 16 ∧
    (fragment 15).all sequential = true ∧
    (fragment 15).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_16 :
    checkPublic (heldAt 16) (fragment 16) = true ∧
    checkStraightLine image 2560 (fragment 16) = true ∧
    finalPublic (heldAt 16) (fragment 16) = heldAt 17 ∧
    (fragment 16).all sequential = true ∧
    (fragment 16).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_17 :
    checkPublic (heldAt 17) (fragment 17) = true ∧
    checkStraightLine image 2720 (fragment 17) = true ∧
    finalPublic (heldAt 17) (fragment 17) = heldAt 18 ∧
    (fragment 17).all sequential = true ∧
    (fragment 17).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_18 :
    checkPublic (heldAt 18) (fragment 18) = true ∧
    checkStraightLine image 2880 (fragment 18) = true ∧
    finalPublic (heldAt 18) (fragment 18) = heldAt 19 ∧
    (fragment 18).all sequential = true ∧
    (fragment 18).length = 40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem fragment_19 :
    checkPublic (heldAt 19) (fragment 19) = true ∧
    checkStraightLine image 3040 (fragment 19) = true ∧
    finalPublic (heldAt 19) (fragment 19) = heldAt 20 ∧
    (fragment 19).all sequential = true ∧
    (fragment 19).length = 40 := by decide +kernel

end Crypto.BlsFp2Mul.ARM64
