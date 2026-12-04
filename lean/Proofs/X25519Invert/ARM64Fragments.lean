import Proofs.X25519Invert.ARM64Call
import Proofs.X25519Invert.ARM64Table
import Proofs.X25519Invert.ARM64Latch

namespace Crypto.X25519.Invert.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

set_option maxRecDepth 8192 in
theorem fragments :
    checkStraightLine image 0 entry = true ∧
    checkStraightLine image 0x44 (prepareOperands 32) = true ∧
    checkStraightLine image 0x54 beforeExponentBranch = true ∧
    decodeAt image 0x60 = some variableShift ∧
    decodeAt image 0x64 = some skipProduct ∧
    checkStraightLine image 0x68 (prepareOperands 0) = true ∧
    checkStraightLine image 0x78 advanceRound = true ∧
    checkStraightLine image 0x80 finish = true := by
  decide +kernel

end Crypto.X25519.Invert.ARM64
