import Proofs.P256Verify.Match
import Proofs.P256Verify.RISCVCallCode
import Proofs.P256Sign.RISCVResidueReplay

namespace Crypto.P256.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Sign.RISCV64 (fetchWords reduction)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.RISCV64.Linked (checkFragment)

def compareR : List Op :=
  [scalar (.load .double 5 2 544) 4,scalar (.xor 14 14 5) 4,
   scalar (.load .double 5 2 552) 4,scalar (.xor 15 15 5) 4,
   scalar (.load .double 5 2 560) 4,scalar (.xor 16 16 5) 4,
   scalar (.load .double 5 2 568) 4,scalar (.xor 17 17 5) 4,
   scalar (.or 14 14 15) 2,scalar (.or 16 16 17) 4,
   scalar (.or 14 14 16) 4,.core (.setIfZero 21 14)]

def checkX := (fetchWords 480 2 ++ reduction) ++ compareR

set_option maxRecDepth 95000
set_option maxHeartbeats 120000000

theorem compare_bytes : span 476 50 = checkX := by decide +kernel

theorem compare_checked (base : BitVec 64) : checkFragment (program base) () 1610 checkX = true := by
  change checkFragment (program 0) () 1610 checkX = true
  decide +kernel

end Crypto.P256.Verify.RISCV64
