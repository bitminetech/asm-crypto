import Proofs.Secp256k1Sign.RISCVControl
import Proofs.Secp256k1Sign.RISCVGrants

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants)

set_option maxRecDepth 70000
set_option maxHeartbeats 85000000

theorem seedControl_checked (base : Addr) :
    checkFragment (program base) () 0x586 seedControl = true := by
  change checkFragment (program 0) () 0x586 seedControl = true
  decide +kernel

theorem countControl_checked (base : Addr) :
    checkFragment (program base) () 0x5e6 countControl = true := by
  change checkFragment (program 0) () 0x5e6 countControl = true
  decide +kernel

theorem retryControl_checked (base : Addr) :
    checkFragment (program base) () 0x984 retryControl = true := by
  change checkFragment (program 0) () 0x984 retryControl = true
  decide +kernel

theorem testSeed_checked (base : Addr) :
    checkFragment (program base) () 0x5ee testSeed = true := by
  change checkFragment (program 0) () 0x5ee testSeed = true
  decide +kernel

theorem testFirst_checked (base : Addr) :
    checkFragment (program base) () 0x5f6 testFirst = true := by
  change checkFragment (program 0) () 0x5f6 testFirst = true
  decide +kernel

theorem secondSeed_checked (base : Addr) :
    checkFragment (program base) () 0x5fa secondSeed = true := by
  change checkFragment (program 0) () 0x5fa secondSeed = true
  decide +kernel

end Crypto.Secp256k1.Sign.RISCV64
