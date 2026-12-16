import Proofs.BlsG2Mul.X86StandardReplay
import Proofs.BlsG2Mul.NativeLayout

namespace Crypto.BlsG2Mul.Standard.X86_64
open Crypto.P256.PointMul.X86_64 (decodeChunk)

def span (start count : Nat) := (((instructions.drop start).take count).mapM decodeChunk).getD []
def enter := span 0 91
def doubleArgs := span 91 2
def doubleCall := span 93 1
def prep := span 94 88
def selectRound := span 182 9
def addArgs := span 191 3
def addCall := span 194 1
def latch := span 195 2
def finish := span 197 83
def finalCall := span 280 1
def leave := span 281 9

set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

theorem checked_blocks :
    checkFragment 0 enter = true ∧
    checkFragment 332 doubleArgs = true ∧
    checkFragment 344 prep = true ∧
    checkFragment 682 selectRound = true ∧
    checkFragment 725 addArgs = true ∧
    checkFragment 745 latch = true ∧
    checkFragment 755 finish = true ∧
    checkFragment 1085 leave = true := by decide +kernel

theorem exact_block_lengths :
    enter.length = 91 ∧ doubleArgs.length = 2 ∧ prep.length = 88 ∧
    selectRound.length = 9 ∧ addArgs.length = 3 ∧ latch.length = 2 ∧
    finish.length = 83 ∧ leave.length = 9 := by decide +kernel

theorem complete_partition :
    instructions.mapM decodeChunk = some
      (enter ++ doubleArgs ++ doubleCall ++ prep ++ selectRound ++ addArgs ++ addCall ++
        latch ++ finish ++ finalCall ++ leave) ∧
    doubleCall.length = 1 ∧ addCall.length = 1 ∧ finalCall.length = 1 ∧
    decodeAt 339 = doubleCall.head? ∧ decodeAt 740 = addCall.head? ∧
    decodeAt 1080 = finalCall.head? := by decide +kernel

#print axioms complete_partition
#print axioms checked_blocks
#print axioms exact_block_lengths
end Crypto.BlsG2Mul.Standard.X86_64
