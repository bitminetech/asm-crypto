import Proofs.P256Sign.RISCVDispatch
import Proofs.P256Sign.RISCVGrants

namespace Crypto.P256.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants)

set_option maxRecDepth 70000
set_option maxHeartbeats 85000000

theorem exhaustion_checked (base : Addr) :
    checkFragment (program base) () 0x98c exhaustion = true := by
  change checkFragment (program 0) () 0x98c exhaustion = true
  decide +kernel

theorem recovery_checked (base : Addr) :
    checkFragment (program base) () 0x992 recovery = true := by
  change checkFragment (program 0) () 0x992 recovery = true
  decide +kernel

theorem startOutput_checked (base : Addr) :
    checkFragment (program base) () 0xa20 startOutput = true := by
  change checkFragment (program 0) () 0xa20 startOutput = true
  decide +kernel

theorem emitPart_checked (base : Addr) :
    checkFragment (program base) () 0xa24 emitPart = true := by
  change checkFragment (program 0) () 0xa24 emitPart = true
  decide +kernel

theorem prepareS_checked (base : Addr) :
    checkFragment (program base) () 0xb28 prepareS = true := by
  change checkFragment (program 0) () 0xb28 prepareS = true
  decide +kernel

theorem okCode_checked (base : Addr) :
    checkFragment (program base) () 0xb34 okCode = true := by
  change checkFragment (program 0) () 0xb34 okCode = true
  decide +kernel

end Crypto.P256.Sign.RISCV64
