import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCode
import Proofs.BlsG1Mul.RISCVStandardCall

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def enter := span 0 28
def enterOps : List Op :=
  [scalar (.addi 2 2 (-112#64)) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 1 2 0#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 8 2 8#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 9 2 16#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 18 2 24#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 19 2 32#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 20 2 40#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 21 2 48#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 22 2 56#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 23 2 64#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 24 2 72#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 25 2 80#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 26 2 88#64) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 27 2 96#64) 2,
   scalar (.add 9 0 10) 2,
   scalar (.add 18 0 11) 2,
   scalar (.add 19 0 12) 2,
   scalar (.add 20 0 13) 2,
   scalar (.add 21 0 14) 2,
   scalar (.add 22 0 15) 2,
   scalar (.add 23 0 16) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 24 9 16#64) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 25 18 16#64) 4,
   scalar (.add 7 24 25) 4,
   scalar (.add 5 0 7) 2,
   scalar (.addi 5 5 256#64) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 6 22 0#64) 4,
   scalar (.srli 6 6 13#6) 4]

theorem enter_bytes : enter = enterOps := by decide +kernel

def capacity := span 28 1
def capacityOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.ltu) 6 5 354#64) 4]

theorem capacity_bytes : capacity = capacityOps := by decide +kernel

def sizeA := span 29 2
def sizeAOps : List Op :=
  [scalar (.addi 22 22 8#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 5 19 16#64) 4]

theorem sizeA_bytes : sizeA = sizeAOps := by decide +kernel

def matchA := span 31 1
def matchAOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.ne) 5 25 376#64) 4]

theorem matchA_bytes : matchA = matchAOps := by decide +kernel

def sizeB := span 32 1
def sizeBOps : List Op :=
  [scalar (.load (Crypto.RISCV64.Width.double) 5 20 16#64) 4]

theorem sizeB_bytes : sizeB = sizeBOps := by decide +kernel

def matchB := span 33 1
def matchBOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.ne) 5 25 368#64) 4]

theorem matchB_bytes : matchB = matchBOps := by decide +kernel

def sizeC := span 34 1
def sizeCOps : List Op :=
  [scalar (.load (Crypto.RISCV64.Width.double) 5 21 16#64) 4]

theorem sizeC_bytes : sizeC = sizeCOps := by decide +kernel

def matchC := span 35 1
def matchCOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.ne) 5 25 360#64) 4]

theorem matchC_bytes : matchC = matchCOps := by decide +kernel

def request := span 36 21
def requestOps : List Op :=
  [scalar (.load (Crypto.RISCV64.Width.double) 5 9 8#64) 4,
   scalar (.add 9 9 5) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 5 18 8#64) 4,
   scalar (.add 18 18 5) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 5 19 8#64) 4,
   scalar (.add 19 19 5) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 5 20 8#64) 4,
   scalar (.add 20 20 5) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 5 21 8#64) 4,
   scalar (.add 21 21 5) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 24 22 0#64) 4,
   scalar (.addi 5 0 4096#64) 2,
   scalar (.addi 5 5 (-1808#64)) 4,
   scalar (.add 5 5 22) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 5 22 8#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 25 22 16#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 18 22 24#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 19 22 32#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 20 22 40#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 21 22 48#64) 4,
   scalar (.addi 26 0 0#64) 2]

theorem request_bytes : request = requestOps := by decide +kernel

def commitExit := span 57 1
def commitExitOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.geu) 26 24 48#64) 4]

theorem commitExit_bytes : commitExit = commitExitOps := by decide +kernel

def commitArgs := span 58 10
def commitArgsOps : List Op :=
  [scalar (.addi 5 0 48#64) 4,
   .core (.core (.mul false 10 26 5)),
   scalar (.add 10 10 9) 2,
   scalar (.slli 6 26 3#6) 4,
   scalar (.addi 7 0 4096#64) 2,
   scalar (.addi 7 7 (-1808#64)) 4,
   scalar (.add 7 7 22) 2,
   scalar (.add 6 6 7) 2,
   scalar (.store (Crypto.RISCV64.Width.double) 10 6 0#64) 4,
   scalar (.addi 11 22 96#64) 4]

theorem commitArgs_bytes : commitArgs = commitArgsOps := by decide +kernel

def validateCall := span 68 1
theorem validateCall_bytes : validateCall = [linkedCall riscvValidateDelta riscvValidateCall] := by decide +kernel

def commitBad := span 69 1
def commitBadOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.ne) 10 0 280#64) 4]

theorem commitBad_bytes : commitBad = commitBadOps := by decide +kernel

def commitNext := span 70 1
def commitNextOps : List Op :=
  [scalar (.addi 26 26 1#64) 2]

theorem commitNext_bytes : commitNext = commitNextOps := by decide +kernel

def commitBack := span 71 1
def commitBackOps : List Op :=
  [scalar (.jump (-46#64)) 2]

theorem commitBack_bytes : commitBack = commitBackOps := by decide +kernel

def startIndex := span 72 1
def startIndexOps : List Op :=
  [scalar (.addi 6 0 0#64) 2]

theorem startIndex_bytes : startIndex = startIndexOps := by decide +kernel

def indexExit := span 73 1
def indexExitOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.geu) 6 25 22#64) 4]

theorem indexExit_bytes : indexExit = indexExitOps := by decide +kernel

def readIndex := span 74 3
def readIndexOps : List Op :=
  [scalar (.slli 7 6 3#6) 4,
   scalar (.add 7 7 18) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 7 7 0#64) 4]

theorem readIndex_bytes : readIndex = readIndexOps := by decide +kernel

def indexBad := span 77 1
def indexBadOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.geu) 7 24 288#64) 4]

theorem indexBad_bytes : indexBad = indexBadOps := by decide +kernel

def indexNext := span 78 1
def indexNextOps : List Op :=
  [scalar (.addi 6 6 1#64) 2]

theorem indexNext_bytes : indexNext = indexNextOps := by decide +kernel

def indexBack := span 79 1
def indexBackOps : List Op :=
  [scalar (.jump (-20#64)) 2]

theorem indexBack_bytes : indexBack = indexBackOps := by decide +kernel

def indicesArgs := span 80 2
def indicesArgsOps : List Op :=
  [scalar (.add 10 0 19) 2,
   scalar (.addi 11 22 16#64) 4]

theorem indicesArgs_bytes : indicesArgs = indicesArgsOps := by decide +kernel

def indicesCall := span 82 1
theorem indicesCall_bytes : indicesCall = [linkedCall riscvIndicesDelta riscvIndicesCall] := by decide +kernel

def indicesBad := span 83 1
def indicesBadOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.ne) 10 0 144#64) 2]

theorem indicesBad_bytes : indicesBad = indicesBadOps := by decide +kernel

def startProof := span 84 1
def startProofOps : List Op :=
  [scalar (.addi 26 0 0#64) 2]

theorem startProof_bytes : startProof = startProofOps := by decide +kernel

def proofExit := span 85 1
def proofExitOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.geu) 26 25 30#64) 4]

theorem proofExit_bytes : proofExit = proofExitOps := by decide +kernel

def proofArgs := span 86 4
def proofArgsOps : List Op :=
  [scalar (.addi 5 0 48#64) 4,
   .core (.core (.mul false 10 26 5)),
   scalar (.add 10 10 21) 2,
   scalar (.addi 11 22 96#64) 4]

theorem proofArgs_bytes : proofArgs = proofArgsOps := by decide +kernel

def proofCall := span 90 1
theorem proofCall_bytes : proofCall = [linkedCall riscvValidateDelta riscvProofCall] := by decide +kernel

def proofBad := span 91 1
def proofBadOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.ne) 10 0 276#64) 4]

theorem proofBad_bytes : proofBad = proofBadOps := by decide +kernel

def proofNext := span 92 1
def proofNextOps : List Op :=
  [scalar (.addi 26 26 1#64) 2]

theorem proofNext_bytes : proofNext = proofNextOps := by decide +kernel

def proofBack := span 93 1
def proofBackOps : List Op :=
  [scalar (.jump (-28#64)) 2]

theorem proofBack_bytes : proofBack = proofBackOps := by decide +kernel

def startCell := span 94 1
def startCellOps : List Op :=
  [scalar (.addi 26 0 0#64) 2]

theorem startCell_bytes : startCell = startCellOps := by decide +kernel

def cellExit := span 95 1
def cellExitOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.geu) 26 25 32#64) 4]

theorem cellExit_bytes : cellExit = cellExitOps := by decide +kernel

def parseArgs := span 96 5
def parseArgsOps : List Op :=
  [scalar (.addi 12 22 240#64) 4,
   scalar (.slli 10 26 11#6) 4,
   scalar (.add 10 10 20) 2,
   scalar (.auipc 11 0#64) 4,
   scalar (.addi 11 11 1854#64) 4]

theorem parseArgs_bytes : parseArgs = parseArgsOps := by decide +kernel

def parseCall := span 101 1
theorem parseCall_bytes : parseCall = [linkedCall riscvParseDelta riscvParseCall] := by decide +kernel

def cellBad := span 102 1
def cellBadOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.ne) 10 0 82#64) 2]

theorem cellBad_bytes : cellBad = cellBadOps := by decide +kernel

def cellNext := span 103 1
def cellNextOps : List Op :=
  [scalar (.addi 26 26 1#64) 2]

theorem cellNext_bytes : cellNext = cellNextOps := by decide +kernel

def cellBack := span 104 1
def cellBackOps : List Op :=
  [scalar (.jump (-30#64)) 2]

theorem cellBack_bytes : cellBack = cellBackOps := by decide +kernel

def hashArgs := span 105 17
def hashArgsOps : List Op :=
  [scalar (.add 10 0 22) 2,
   scalar (.addi 5 0 4096#64) 2,
   scalar (.addi 5 5 (-1808#64)) 4,
   scalar (.add 11 22 5) 4,
   scalar (.slli 5 24 3#6) 4,
   scalar (.add 11 11 5) 2,
   scalar (.addi 12 22 64#64) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 5 10 0#64) 4,
   scalar (.load (Crypto.RISCV64.Width.double) 6 10 16#64) 4,
   scalar (.addi 7 0 48#64) 4,
   .core (.core (.mul false 5 5 7)),
   scalar (.addi 7 0 4096#64) 2,
   scalar (.addi 7 7 (-1984#64)) 4,
   .core (.core (.mul false 6 6 7)),
   scalar (.add 5 5 6) 2,
   scalar (.addi 5 5 112#64) 4,
   scalar (.store (Crypto.RISCV64.Width.double) 5 11 0#64) 4]

theorem hashArgs_bytes : hashArgs = hashArgsOps := by decide +kernel

def hashCall := span 122 1
theorem hashCall_bytes : hashCall = [linkedCall riscvHashDelta riscvHashCall] := by decide +kernel

def hashBad := span 123 1
def hashBadOps : List Op :=
  [scalar (.branch (Crypto.RISCV64.Branch.ne) 10 0 14#64) 2]

theorem hashBad_bytes : hashBad = hashBadOps := by decide +kernel

def encodeArgs := span 124 2
def encodeArgsOps : List Op :=
  [scalar (.addi 10 22 64#64) 4,
   scalar (.add 11 0 23) 2]

theorem encodeArgs_bytes : encodeArgs = encodeArgsOps := by decide +kernel

def encodeCall := span 126 1
theorem encodeCall_bytes : encodeCall = [linkedCall riscvEncodeDelta riscvEncodeCall] := by decide +kernel

def success := span 127 1
def successOps : List Op :=
  [scalar (.addi 10 0 0#64) 2]

theorem success_bytes : success = successOps := by decide +kernel

def finish := span 128 15
def finishOps : List Op :=
  [scalar (.load (Crypto.RISCV64.Width.double) 1 2 0#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 8 2 8#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 9 2 16#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 18 2 24#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 19 2 32#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 20 2 40#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 21 2 48#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 22 2 56#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 23 2 64#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 24 2 72#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 25 2 80#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 26 2 88#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 27 2 96#64) 2,
   scalar (.addi 2 2 112#64) 2,
   scalar (.ret) 2]

theorem finish_bytes : finish = finishOps := by decide +kernel

def shortSpace := span 143 16
def shortSpaceOps : List Op :=
  [scalar (.addi 10 0 1#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 1 2 0#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 8 2 8#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 9 2 16#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 18 2 24#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 19 2 32#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 20 2 40#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 21 2 48#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 22 2 56#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 23 2 64#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 24 2 72#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 25 2 80#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 26 2 88#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 27 2 96#64) 2,
   scalar (.addi 2 2 112#64) 2,
   scalar (.ret) 2]

theorem shortSpace_bytes : shortSpace = shortSpaceOps := by decide +kernel

def mismatch := span 159 16
def mismatchOps : List Op :=
  [scalar (.addi 10 0 15#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 1 2 0#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 8 2 8#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 9 2 16#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 18 2 24#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 19 2 32#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 20 2 40#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 21 2 48#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 22 2 56#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 23 2 64#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 24 2 72#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 25 2 80#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 26 2 88#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 27 2 96#64) 2,
   scalar (.addi 2 2 112#64) 2,
   scalar (.ret) 2]

theorem mismatch_bytes : mismatch = mismatchOps := by decide +kernel

def badCommit := span 175 16
def badCommitOps : List Op :=
  [scalar (.addi 10 0 13#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 1 2 0#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 8 2 8#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 9 2 16#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 18 2 24#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 19 2 32#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 20 2 40#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 21 2 48#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 22 2 56#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 23 2 64#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 24 2 72#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 25 2 80#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 26 2 88#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 27 2 96#64) 2,
   scalar (.addi 2 2 112#64) 2,
   scalar (.ret) 2]

theorem badCommit_bytes : badCommit = badCommitOps := by decide +kernel

def badIndex := span 191 16
def badIndexOps : List Op :=
  [scalar (.addi 10 0 17#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 1 2 0#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 8 2 8#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 9 2 16#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 18 2 24#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 19 2 32#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 20 2 40#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 21 2 48#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 22 2 56#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 23 2 64#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 24 2 72#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 25 2 80#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 26 2 88#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 27 2 96#64) 2,
   scalar (.addi 2 2 112#64) 2,
   scalar (.ret) 2]

theorem badIndex_bytes : badIndex = badIndexOps := by decide +kernel

def badProof := span 207 16
def badProofOps : List Op :=
  [scalar (.addi 10 0 14#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 1 2 0#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 8 2 8#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 9 2 16#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 18 2 24#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 19 2 32#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 20 2 40#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 21 2 48#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 22 2 56#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 23 2 64#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 24 2 72#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 25 2 80#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 26 2 88#64) 2,
   scalar (.load (Crypto.RISCV64.Width.double) 27 2 96#64) 2,
   scalar (.addi 2 2 112#64) 2,
   scalar (.ret) 2]

theorem badProof_bytes : badProof = badProofOps := by decide +kernel

theorem partition : span 0 223 =
    enter ++ capacity ++ sizeA ++ matchA ++ sizeB ++
    matchB ++ sizeC ++ matchC ++ request ++ commitExit ++
    commitArgs ++ validateCall ++ commitBad ++ commitNext ++ commitBack ++
    startIndex ++ indexExit ++ readIndex ++ indexBad ++ indexNext ++
    indexBack ++ indicesArgs ++ indicesCall ++ indicesBad ++ startProof ++
    proofExit ++ proofArgs ++ proofCall ++ proofBad ++ proofNext ++
    proofBack ++ startCell ++ cellExit ++ parseArgs ++ parseCall ++
    cellBad ++ cellNext ++ cellBack ++ hashArgs ++ hashCall ++
    hashBad ++ encodeArgs ++ encodeCall ++ success ++ finish ++
    shortSpace ++ mismatch ++ badCommit ++ badIndex ++ badProof := by decide +kernel

end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
