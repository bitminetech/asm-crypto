import Proofs.Secp256k1Sign.X86Control
import Proofs.Secp256k1Sign.X86Grants

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open ECDH.X86_64 (observes formChecked)
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000

theorem seedControl_checked (os) : checkFragment os 0x399 seedControl = true := by cases os <;> decide +kernel

theorem countControl_checked (os) : checkFragment os 0x467 countControl = true := by cases os <;> decide +kernel

theorem retryControl_checked (os) : checkFragment os 0x7aa retryControl = true := by cases os <;> decide +kernel

end Crypto.Secp256k1.Sign.X86_64
