import Proofs.Secp256k1Verify.RISCVFinish
import Proofs.Secp256k1Verify.RISCVCalls

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.RISCV64.Linked (checkFragment)

def pointers : List Op :=
  [scalar (.add 9 0 10) 2,scalar (.add 18 0 11) 2,scalar (.add 19 0 12) 2,scalar (.add 20 0 13) 2,
   scalar (.auipc 25 4096) 4,scalar (.addi 25 25 2016) 4,scalar (.add 11 0 2) 2,scalar (.add 10 0 9) 2]

set_option maxRecDepth 92000
set_option maxHeartbeats 40000000

theorem pointer_bytes : span 14 8 = pointers := by decide +kernel

theorem pointers_checked (base : BitVec 64) :
    checkFragment (program base) () 56 pointers = true := by
  change checkFragment (program 0) () 56 pointers = true
  decide +kernel

end Crypto.Secp256k1.Verify.RISCV64
