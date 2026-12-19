import Proofs.Secp256k1Sign.X86CopyReplay
import Proofs.Secp256k1Sign.X86Grants

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open ECDH.X86_64 (DataGrants parentTrace)
open Crypto.Poly1305.X86_64 (dataEvents data_grants_of_events DataPermitted)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Baseline (Authority)
open Copy (dest source offset)

set_option maxRecDepth 55000
set_option maxHeartbeats 12000000

theorem copy_start_checked (os) : checkFragment os 0x782 copyStart = true := by
  cases os <;> decide +kernel

end Crypto.Secp256k1.Sign.X86_64
