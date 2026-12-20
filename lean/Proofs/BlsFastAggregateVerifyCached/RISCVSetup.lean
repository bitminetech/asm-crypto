import Proofs.BlsFastAggregateVerifyCached.RISCVLinked
import Proofs.BlsCoreVerifyPoint.RISCVBlock

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsCoreVerifyPoint.RISCV64 (scalar copyCycle)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def firstKey := scalar (.add 18 11 5) 4
def startX := [firstKey,scalar (.auipc 29 16384) 4, scalar (.addi 29 29 378) 4,
  scalar (.addi 29 29 56) 4, scalar (.add 30 0 2) 2, scalar (.addi 7 0 6) 2]
def startY := [scalar (.auipc 29 16384) 4, scalar (.addi 29 29 344) 4,
  scalar (.addi 29 29 56) 4, scalar (.addi 30 2 48) 4, scalar (.addi 7 0 6) 2]
def startZ := [scalar (.addi 30 2 96) 4,scalar (.addi 7 0 6) 2]
def zeroRound := [scalar (.store .double 0 30 0) 4,scalar (.addi 30 30 8) 2,
  scalar (.addi 7 7 (-1)) 2,scalar (.branch .ne 7 0 (-8)) 4]

theorem first_checked : checkFragment 74 startX = true := by decide +kernel
theorem copyX_checked : checkFragment 94 copyCycle = true := by decide +kernel
theorem second_checked : checkFragment 112 startY = true := by decide +kernel
theorem copyY_checked : checkFragment 130 copyCycle = true := by decide +kernel
theorem third_checked : checkFragment 148 startZ = true := by decide +kernel
theorem clear_checked : checkFragment 154 zeroRound = true := by decide +kernel

#print axioms first_checked
#print axioms copyX_checked
#print axioms second_checked
#print axioms copyY_checked
#print axioms third_checked
#print axioms clear_checked

end Crypto.BlsFastAggregateVerifyCached.RISCV64
