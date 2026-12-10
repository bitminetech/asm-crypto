import Proofs.BlsG1Mul.ARMStandardInfinityInit

set_option autoImplicit false
set_option maxRecDepth 16000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

theorem one_sites :
    checkStraightLine (routineImage Crypto.BlsG1MulStandardImage.arm64Instructions) 44 (oneCode 0xca2c#64 0) = true ∧
    checkStraightLine (routineImage Crypto.BlsG1MulStandardImage.arm64Instructions) 80 (oneCode 0xca08#64 48) = true ∧
    checkStraightLine (routineImage Crypto.BlsG1MulStandardImage.arm64Instructions) 148 (oneCode 0xc9c4#64 144) = true ∧
    checkStraightLine (routineImage Crypto.BlsG1MulStandardImage.arm64Instructions) 184 (oneCode 0xc9a0#64 192) = true ∧
    checkStraightLine (routineImage Crypto.BlsG1MulStandardImage.arm64Instructions) 316 (oneCode 0xc91c#64 144) = true ∧
    checkStraightLine (routineImage Crypto.BlsG1MulStandardImage.arm64Instructions) 352 (oneCode 0xc8f8#64 192) = true := by
  decide +kernel

theorem zero_sites :
    checkStraightLine (routineImage Crypto.BlsG1MulStandardImage.arm64Instructions) 116 (zeroCode 96) = true ∧
    checkStraightLine (routineImage Crypto.BlsG1MulStandardImage.arm64Instructions) 220 (zeroCode 240) = true ∧
    checkStraightLine (routineImage Crypto.BlsG1MulStandardImage.arm64Instructions) 388 (zeroCode 240) = true := by
  decide +kernel


#print axioms one_sites
#print axioms zero_sites
end Crypto.BlsG1Mul.ARM64.Standard
