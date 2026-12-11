import Proofs.X25519Invert.ARM64Call
import Proofs.X25519Invert.ARM64Table
import Proofs.X25519Invert.ARM64Latch

namespace Crypto.X25519.Invert.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

set_option maxRecDepth 8192 in
theorem fragments :
    checkStraightLine image 0 entry = true ∧
    checkStraightLine image 0x38 squareOperands = true ∧
    checkStraightLine image 0x48 beforeExponentBranch = true ∧
    decodeAt image 0x54 = some variableShift ∧
    decodeAt image 0x58 = some skipProduct ∧
    checkStraightLine image 0x5c multiplyOperands = true ∧
    checkStraightLine image 0x80 advanceRound = true ∧
    checkStraightLine image 0x88 finish = true ∧
    decodeAt image 0x6c = some (.b 20) ∧
    checkStraightLine image 0x70 retainSquare = true := by
  decide +kernel

end Crypto.X25519.Invert.ARM64
