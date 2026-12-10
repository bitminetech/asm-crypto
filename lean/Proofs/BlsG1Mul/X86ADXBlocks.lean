import Proofs.BlsG1Mul.X86ADXReplay

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open Crypto.P256.PointMul.X86_64 (decodeChunk)

def span (start count : Nat) := (((instructions.drop start).take count).mapM decodeChunk).getD []
def enter := span 0 53
def doubleArgs := span 53 2
def doubleCall := span 55 1
def prep := span 56 50
def selectRound := span 106 9
def addArgs := span 115 3
def addCall := span 118 1
def latch := span 119 2
def finish := span 121 45
def finalCall := span 166 1
def leave := span 167 9

set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

theorem checked_blocks :
    checkFragment 0 enter = true ∧
    checkFragment 196 doubleArgs = true ∧
    checkFragment 213 prep = true ∧
    checkFragment 415 selectRound = true ∧
    checkFragment 458 addArgs = true ∧
    checkFragment 483 latch = true ∧
    checkFragment 493 finish = true ∧
    checkFragment 687 leave = true := by decide +kernel

theorem exact_block_lengths :
    enter.length = 53 ∧ doubleArgs.length = 2 ∧ prep.length = 50 ∧
    selectRound.length = 9 ∧ addArgs.length = 3 ∧ latch.length = 2 ∧
    finish.length = 45 ∧ leave.length = 9 := by decide +kernel

theorem complete_partition :
    instructions.mapM decodeChunk = some
      (enter ++ doubleArgs ++ doubleCall ++ prep ++ selectRound ++ addArgs ++ addCall ++
        latch ++ finish ++ finalCall ++ leave) ∧
    doubleCall.length = 1 ∧ addCall.length = 1 ∧ finalCall.length = 1 ∧
    decodeAt 208 = doubleCall.head? ∧ decodeAt 478 = addCall.head? ∧
    decodeAt 682 = finalCall.head? := by decide +kernel

#print axioms complete_partition
#print axioms checked_blocks
#print axioms exact_block_lengths
end Crypto.BlsG1Mul.Standard.X86_64.ADX
