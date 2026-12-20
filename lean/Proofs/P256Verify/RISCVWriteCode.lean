import Proofs.P256Verify.RISCVRestore

namespace Crypto.P256.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.RISCV64.Linked (checkFragment)

def publish : List Op :=
  [scalar (.store .double 21 20 0) 4, scalar (.addi 10 0 0) 2]

set_option maxRecDepth 95000
set_option maxHeartbeats 120000000

theorem publish_bytes : span 526 2 = publish := by decide +kernel

theorem opening_checked (base : BitVec 64) : checkFragment (program base) () 0 saveCode = true := by
  change checkFragment (program 0) () 0 saveCode = true
  decide +kernel

theorem publish_checked (base : BitVec 64) : checkFragment (program base) () 1798 publish = true := by
  change checkFragment (program 0) () 1798 publish = true
  decide +kernel

end Crypto.P256.Verify.RISCV64
