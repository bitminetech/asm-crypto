import Proofs.Ed25519PublicKey.LinkedScope

namespace Crypto.Ed25519.PublicKey

private def shaOffsets : LinkedProfile → Nat × Nat × Nat × Nat × Nat
  | .x86Unix | .x86Windows => (80, 176, 496, 784, 1920)
  | .armUnix | .armWindows => (112, 160, 464, 704, 1640)
  | .rvLinux => (96, 176, 464, 784, 2328)

theorem sha_compressionRegion_offsets (profile : LinkedProfile) :
    let root := (routineExtent profile .sha512).1
    let offsets := shaOffsets profile
    (routineExtent profile .shaInit).1 = root + BitVec.ofNat 64 offsets.1 ∧
      (routineExtent profile .shaUpdate).1 = root + BitVec.ofNat 64 offsets.2.1 ∧
      (routineExtent profile .shaFinal).1 = root + BitVec.ofNat 64 offsets.2.2.1 ∧
      (routineExtent profile .shaBlocks).1 = root + BitVec.ofNat 64 offsets.2.2.2.1 ∧
      (literalExtent profile .roundConstants).1 = root + BitVec.ofNat 64 offsets.2.2.2.2 ∧
      (literalExtent profile .initialHash).1 = (literalExtent profile .roundConstants).1 + 640#64 := by
  cases profile <;> decide +kernel

theorem arm_shaCountOffset (windows : Bool) :
    let profile := if windows then LinkedProfile.armWindows else .armUnix
    literalExtent profile .blockCount = ((routineExtent profile .sha512).1 + 2344#64, 8) := by
  cases windows <;> decide +kernel

theorem arm_shaFinalCountOffset (windows : Bool) :
    let profile := if windows then LinkedProfile.armWindows else .armUnix
    literalExtent profile .blockCount = ((routineExtent profile .shaFinal).1 + 1880#64, 8) := by
  cases windows <;> decide +kernel

theorem arm_shaInitPoolOffset (windows : Bool) :
    let profile := if windows then LinkedProfile.armWindows else .armUnix
    literalExtent profile .initialHash = ((routineExtent profile .shaInit).1 + 2168#64, 64) := by
  cases windows <;> decide +kernel

end Crypto.Ed25519.PublicKey
