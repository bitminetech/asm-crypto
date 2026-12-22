import Proofs.Secp256k1Sign.X86Dispatch
import Proofs.Secp256k1Sign.X86Grants

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open ECDH.X86_64 (observes formChecked)
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000

theorem exhaustion_checked (os) : checkFragment os 0x7b6 exhaustion = true := by cases os <;> decide +kernel
theorem recovery_checked (os) : checkFragment os 0x7c4 recovery = true := by cases os <;> decide +kernel

theorem success_checked (os) : checkFragment os 0x80a success = true := by cases os <;> decide +kernel

end Crypto.Secp256k1.Sign.X86_64
