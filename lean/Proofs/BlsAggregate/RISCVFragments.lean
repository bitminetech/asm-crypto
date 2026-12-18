import Proofs.BlsAggregate.RISCVCode
import Proofs.ModularAdd.RISCVReplay

namespace Crypto.BlsAggregate.RISCV64

open Crypto.BlsAggregate.Image

set_option maxRecDepth 28000
set_option maxHeartbeats 19000000

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def callAt (off : Nat) (delta : Int) : Op :=
  .core (.core (.core (.jal 1 (BitVec.ofInt 64 (delta - off)))))

def beginX := span 19 6
def copyX := span 25 6
def padX := span 31 2
def clearX := span 33 4
def beginY := span 37 5
def copyY := span 42 6
def padY := span 48 2
def clearY := span 50 4
def selectBuffers := span 54 2

theorem setup_bytes : setup =
    beginX ++ copyX ++ padX ++ clearX ++ beginY ++ copyY ++ padY ++ clearY ++ selectBuffers := by decide +kernel

theorem calls_exact :
    parseCall = [callAt 190 riscvUncompressDelta] ∧
    addCall = [callAt 202 riscvAddDelta] ∧
    compressCall = [callAt 226 riscvCompressDelta] := by
  decide +kernel

theorem fragments :
    checkFragment riscvInstructions 0 capture = true ∧
    checkFragment riscvInstructions 72 beginX = true ∧
    checkFragment riscvInstructions 90 copyX = true ∧
    checkFragment riscvInstructions 108 padX = true ∧
    checkFragment riscvInstructions 114 clearX = true ∧
    checkFragment riscvInstructions 126 beginY = true ∧
    checkFragment riscvInstructions 144 copyY = true ∧
    checkFragment riscvInstructions 162 padY = true ∧
    checkFragment riscvInstructions 168 clearY = true ∧
    checkFragment riscvInstructions 180 selectBuffers = true ∧
    checkFragment riscvInstructions 186 parseArgs = true ∧
    checkFragment riscvInstructions 190 parseCall = true ∧
    checkFragment riscvInstructions 194 gate = true ∧
    checkFragment riscvInstructions 196 addArgs = true ∧
    checkFragment riscvInstructions 202 addCall = true ∧
    checkFragment riscvInstructions 206 exchange = true ∧
    checkFragment riscvInstructions 212 iterate = true ∧
    checkFragment riscvInstructions 222 compressArgs = true ∧
    checkFragment riscvInstructions 226 compressCall = true ∧
    checkFragment riscvInstructions 230 success = true ∧
    checkFragment riscvInstructions 234 emptyList = true ∧
    checkFragment riscvInstructions 238 invalidSignature = true ∧
    checkFragment riscvInstructions 240 restore = true := by
  decide +kernel

#print axioms setup_bytes
#print axioms calls_exact
#print axioms fragments

end Crypto.BlsAggregate.RISCV64
