import Proofs.BlsAggregateKeys.RISCVEntry
import Proofs.BlsG1Mul.RISCVStandardCopy

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG1Mul.Standard.RISCV64 (roundCopy)

def firstKey := scalar (.add 19 19 9) 2
def startX := [scalar (.auipc 29 24576) 4, scalar (.addi 29 29 (-470)) 4,
  scalar (.addi 29 29 56) 4, scalar (.add 30 0 2) 2, scalar (.addi 7 0 6) 2]
def startY := [scalar (.auipc 29 24576) 4, scalar (.addi 29 29 (-504)) 4,
  scalar (.addi 29 29 56) 4, scalar (.addi 30 2 48) 4, scalar (.addi 7 0 6) 2]
def startZ := [scalar (.addi 30 2 96) 4,scalar (.addi 7 0 6) 2]
def zeroRound := [scalar (.store .double 0 30 0) 4,scalar (.addi 30 30 8) 2,
  scalar (.addi 7 7 (-1)) 2,scalar (.branch .ne 7 0 (-8)) 4]

theorem setX_bytes : setX = firstKey :: startX := by decide +kernel
theorem writeX_bytes : writeX = roundCopy := by decide +kernel
theorem setY_bytes : setY = startY := by decide +kernel
theorem writeY_bytes : writeY = roundCopy := by decide +kernel
theorem setZ_bytes : setZ = startZ := by decide +kernel
theorem writeZ_bytes : writeZ = zeroRound := by decide +kernel

end Crypto.BlsAggregateKeys.RISCV64
