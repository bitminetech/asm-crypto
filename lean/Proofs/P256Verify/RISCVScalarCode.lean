import Proofs.P256Verify.RISCVInput
import Proofs.P256Sign.RISCVGate
import Proofs.P256Sign.RISCVStore
import Proofs.P256Sign.RISCVReduction

namespace Crypto.P256.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Sign.RISCV64 (reduction storeWords compareGate )

open Crypto.RISCV64.Linked (checkFragment)

def resetFlag := [scalar (.addi 21 0 0) 2]
def zeroGate (first : Bool) :=
  [scalar (.or 5 14 15) 4, scalar (.or 5 5 16) 4, scalar (.or 5 5 17) 4,
   scalar (.branch .eq 5 0 (if first then 1404 else 1004)) 4]
def boundR := compareGate ++ [scalar (.branch .eq 5 0 1332) 4]
def boundS := compareGate ++ [scalar (.branch .eq 5 0 932) 4]

set_option maxRecDepth 90000
set_option maxHeartbeats 130000000

theorem resetFlag_bytes : span 24 1 = resetFlag := by decide +kernel

theorem resetFlag_checked (base : BitVec 64) :
    checkFragment (program base) () 84 resetFlag = true := by
  change checkFragment (program 0) () 84 resetFlag = true
  decide +kernel

theorem readR_bytes : span 25 88 = loadInput .firstHalf := by decide +kernel

theorem readR_checked (base : BitVec 64) :
    checkFragment (program base) () 86 (loadInput .firstHalf) = true := by
  change checkFragment (program 0) () 86 (loadInput .firstHalf) = true
  decide +kernel

theorem zeroR_bytes : span 113 4 = zeroGate true := by decide +kernel

theorem zeroR_checked (base : BitVec 64) :
    checkFragment (program base) () 382 (zeroGate true) = true := by
  change checkFragment (program 0) () 382 (zeroGate true) = true
  decide +kernel

theorem boundR_bytes : span 117 18 = boundR := by decide +kernel

theorem boundR_checked (base : BitVec 64) :
    checkFragment (program base) () 398 boundR = true := by
  change checkFragment (program 0) () 398 boundR = true
  decide +kernel

theorem saveR_bytes : span 135 4 = storeWords 544 4 4 := by decide +kernel

theorem saveR_checked (base : BitVec 64) :
    checkFragment (program base) () 470 (storeWords 544 4 4) = true := by
  change checkFragment (program 0) () 470 (storeWords 544 4 4) = true
  decide +kernel

theorem readS_bytes : span 139 88 = loadInput .secondHalf := by decide +kernel

theorem readS_checked (base : BitVec 64) :
    checkFragment (program base) () 486 (loadInput .secondHalf) = true := by
  change checkFragment (program 0) () 486 (loadInput .secondHalf) = true
  decide +kernel

theorem zeroS_bytes : span 227 4 = zeroGate false := by decide +kernel

theorem zeroS_checked (base : BitVec 64) :
    checkFragment (program base) () 782 (zeroGate false) = true := by
  change checkFragment (program 0) () 782 (zeroGate false) = true
  decide +kernel

theorem boundS_bytes : span 231 18 = boundS := by decide +kernel

theorem boundS_checked (base : BitVec 64) :
    checkFragment (program base) () 798 boundS = true := by
  change checkFragment (program 0) () 798 boundS = true
  decide +kernel

theorem saveS_bytes : span 249 4 = storeWords 576 4 4 := by decide +kernel

theorem saveS_checked (base : BitVec 64) :
    checkFragment (program base) () 870 (storeWords 576 4 4) = true := by
  change checkFragment (program 0) () 870 (storeWords 576 4 4) = true
  decide +kernel

theorem readE_bytes : span 253 88 = loadInput .digest := by decide +kernel

theorem readE_checked (base : BitVec 64) :
    checkFragment (program base) () 886 (loadInput .digest) = true := by
  change checkFragment (program 0) () 886 (loadInput .digest) = true
  decide +kernel

theorem reduceE_bytes : span 341 34 = reduction := by decide +kernel

theorem reduceE_checked (base : BitVec 64) :
    checkFragment (program base) () 1182 reduction = true := by
  change checkFragment (program 0) () 1182 reduction = true
  decide +kernel

theorem saveE_bytes : span 375 4 = storeWords 608 4 4 := by decide +kernel

theorem saveE_checked (base : BitVec 64) :
    checkFragment (program base) () 1316 (storeWords 608 4 4) = true := by
  change checkFragment (program 0) () 1316 (storeWords 608 4 4) = true
  decide +kernel

end Crypto.P256.Verify.RISCV64
