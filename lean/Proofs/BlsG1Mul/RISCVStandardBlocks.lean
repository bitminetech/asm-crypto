import Proofs.BlsG1Mul.RISCVStandardLinked

namespace Crypto.BlsG1Mul.Standard.RISCV64

open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)
open Crypto.BlsG1MulProfileImage (riscvInstructions)

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []
def enter := span 0 22
def initCopy := span 22 6
def doubleArgs := span 28 3
def doubleCall := span 31 1
def copyArgs := span 32 3
def roundCopy := span 35 6
def bitArgs := span 41 10
def selectRound := span 51 10
def addArgs := span 61 3
def addCall := span 64 1
def latch := span 65 2
def finalArgs := span 67 3
def finalCall := span 70 1
def leave := span 71 16

set_option maxRecDepth 18000
set_option maxHeartbeats 11000000

theorem complete_partition :
    riscvInstructions.mapM decodeChunk = some
      (enter ++ initCopy ++ doubleArgs ++ doubleCall ++ copyArgs ++ roundCopy ++
       bitArgs ++ selectRound ++ addArgs ++ addCall ++ latch ++ finalArgs ++ finalCall ++ leave) ∧
    enter.length = 22 ∧ initCopy.length = 6 ∧ doubleArgs.length = 3 ∧
    doubleCall.length = 1 ∧ copyArgs.length = 3 ∧ roundCopy.length = 6 ∧
    bitArgs.length = 10 ∧ selectRound.length = 10 ∧ addArgs.length = 3 ∧
    addCall.length = 1 ∧ latch.length = 2 ∧ finalArgs.length = 3 ∧
    finalCall.length = 1 ∧ leave.length = 16 := by decide +kernel

private def referenceImages : Crypto.RISCV64.Linked.Images Image where
  bytes
    | .main => riscvInstructions
    | .add r => r.bytes
    | .double r => r.bytes
  address := fun _ => 0
  decoder
    | .main => decodeChunk
    | .add _ | .double _ => decodeChild

theorem checked_blocks (entry : Crypto.RISCV64.CPU) :
    checkFragment (imagesAt entry) .main 0 enter = true ∧
    checkFragment (imagesAt entry) .main 56 initCopy = true ∧
    checkFragment (imagesAt entry) .main 74 doubleArgs = true ∧
    checkFragment (imagesAt entry) .main 86 copyArgs = true ∧
    checkFragment (imagesAt entry) .main 94 roundCopy = true ∧
    checkFragment (imagesAt entry) .main 112 bitArgs = true ∧
    checkFragment (imagesAt entry) .main 144 selectRound = true ∧
    checkFragment (imagesAt entry) .main 178 addArgs = true ∧
    checkFragment (imagesAt entry) .main 188 latch = true ∧
    checkFragment (imagesAt entry) .main 194 finalArgs = true ∧
    checkFragment (imagesAt entry) .main 204 leave = true := by
  change checkFragment referenceImages .main 0 enter = true ∧
    checkFragment referenceImages .main 56 initCopy = true ∧
    checkFragment referenceImages .main 74 doubleArgs = true ∧
    checkFragment referenceImages .main 86 copyArgs = true ∧
    checkFragment referenceImages .main 94 roundCopy = true ∧
    checkFragment referenceImages .main 112 bitArgs = true ∧
    checkFragment referenceImages .main 144 selectRound = true ∧
    checkFragment referenceImages .main 178 addArgs = true ∧
    checkFragment referenceImages .main 188 latch = true ∧
    checkFragment referenceImages .main 194 finalArgs = true ∧
    checkFragment referenceImages .main 204 leave = true
  decide +kernel

theorem pointers_checked (entry : Crypto.RISCV64.CPU) :
    checkFragment (imagesAt entry) .main 36 (span 14 5) = true := by
  change checkFragment referenceImages .main 36 (span 14 5) = true
  decide +kernel

#print axioms pointers_checked
#print axioms complete_partition
#print axioms checked_blocks
end Crypto.BlsG1Mul.Standard.RISCV64
