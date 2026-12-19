import Proofs.Secp256k1Sign.RISCVDispatch
import Proofs.Secp256k1Sign.RISCVGrants

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants)

set_option maxRecDepth 70000
set_option maxHeartbeats 85000000

def tailCode := ((fetchWords 160 2 ++ normalize) ++ emit) ++ okCode

theorem exhaustion_checked (base : Addr) :
    checkFragment (program base) () 0x98c exhaustion = true := by
  change checkFragment (program 0) () 0x98c exhaustion = true
  decide +kernel

theorem recovery_checked (base : Addr) :
    checkFragment (program base) () 0x992 recovery = true := by
  change checkFragment (program 0) () 0x992 recovery = true
  decide +kernel

theorem rSetup_checked (base : Addr) :
    checkFragment (program base) () 0x9e4 rSetup = true := by
  change checkFragment (program 0) () 0x9e4 rSetup = true
  decide +kernel

theorem rLoop_checked (base : Addr) :
    checkFragment (program base) () 0x9ee rLoop = true := by
  change checkFragment (program 0) () 0x9ee rLoop = true
  decide +kernel

theorem tailCode_checked (base : Addr) :
    checkFragment (program base) () 0xa36 tailCode = true := by
  change checkFragment (program 0) () 0xa36 tailCode = true
  decide +kernel

end Crypto.Secp256k1.Sign.RISCV64
