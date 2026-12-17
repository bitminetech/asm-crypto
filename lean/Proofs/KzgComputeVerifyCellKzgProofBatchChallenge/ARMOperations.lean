import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCode

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
open Arm64 (Instr)
def callAt (off : Nat) (delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta - off))

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def enter := span 0 21
def enterOps : List Instr :=
  [.stp .W64 .fp .lr (.PreIndex .sp (-96#64)),
   .addSubImm .W64 .ADD .fp .sp 0#12 false,
   .stp .W64 .x19 .x20 (.Offset .sp 16#64),
   .stp .W64 .x21 .x22 (.Offset .sp 32#64),
   .stp .W64 .x23 .x24 (.Offset .sp 48#64),
   .stp .W64 .x25 .x26 (.Offset .sp 64#64),
   .stp .W64 .x27 .x28 (.Offset .sp 80#64),
   .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR .x21 .xzr .x2 .LSL 0,
   .logicalShift .W64 .ORR .x22 .xzr .x3 .LSL 0,
   .logicalShift .W64 .ORR .x23 .xzr .x4 .LSL 0,
   .logicalShift .W64 .ORR .x24 .xzr .x5 .LSL 0,
   .logicalShift .W64 .ORR .x25 .xzr .x6 .LSL 0,
   .ldr .W64 .X64 false .x26 (.Offset .x19 16#64),
   .ldr .W64 .X64 false .x27 (.Offset .x20 16#64),
   .addSubShift .W64 .ADD .x9 .x26 .x27 .LSL 0,
   .addSubImm .W64 .ADD .x9 .x9 256#12 false,
   .ldr .W64 .X64 false .x10 (.Offset .x24 0#64),
   .bitfield .W64 .UBFM .x10 .x10 13 63,
   .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0]

theorem enter_bytes : enter = enterOps := by decide +kernel

def capacity := span 21 1
def capacityOps : List Instr :=
  [.bCond .CC 380#64]

theorem capacity_bytes : capacity = capacityOps := by decide +kernel

def sizeA := span 22 3
def sizeAOps : List Instr :=
  [.addSubImm .W64 .ADD .x24 .x24 8#12 false,
   .ldr .W64 .X64 false .x9 (.Offset .x21 16#64),
   .addSubShift .W64 .SUBS .xzr .x9 .x27 .LSL 0]

theorem sizeA_bytes : sizeA = sizeAOps := by decide +kernel

def matchA := span 25 1
def matchAOps : List Instr :=
  [.bCond .NE 396#64]

theorem matchA_bytes : matchA = matchAOps := by decide +kernel

def sizeB := span 26 2
def sizeBOps : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x22 16#64),
   .addSubShift .W64 .SUBS .xzr .x9 .x27 .LSL 0]

theorem sizeB_bytes : sizeB = sizeBOps := by decide +kernel

def matchB := span 28 1
def matchBOps : List Instr :=
  [.bCond .NE 384#64]

theorem matchB_bytes : matchB = matchBOps := by decide +kernel

def sizeC := span 29 2
def sizeCOps : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x23 16#64),
   .addSubShift .W64 .SUBS .xzr .x9 .x27 .LSL 0]

theorem sizeC_bytes : sizeC = sizeCOps := by decide +kernel

def matchC := span 31 1
def matchCOps : List Instr :=
  [.bCond .NE 372#64]

theorem matchC_bytes : matchC = matchCOps := by decide +kernel

def request := span 32 16
def requestOps : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x19 8#64),
   .addSubShift .W64 .ADD .x19 .x19 .x9 .LSL 0,
   .ldr .W64 .X64 false .x9 (.Offset .x20 8#64),
   .addSubShift .W64 .ADD .x20 .x20 .x9 .LSL 0,
   .ldr .W64 .X64 false .x9 (.Offset .x21 8#64),
   .addSubShift .W64 .ADD .x21 .x21 .x9 .LSL 0,
   .ldr .W64 .X64 false .x9 (.Offset .x22 8#64),
   .addSubShift .W64 .ADD .x22 .x22 .x9 .LSL 0,
   .ldr .W64 .X64 false .x9 (.Offset .x23 8#64),
   .addSubShift .W64 .ADD .x23 .x23 .x9 .LSL 0,
   .addSubImm .W64 .ADD .x9 .x24 2288#12 false,
   .stp .W64 .x26 .x9 (.Offset .x24 0#64),
   .stp .W64 .x27 .x20 (.Offset .x24 16#64),
   .stp .W64 .x21 .x22 (.Offset .x24 32#64),
   .str .X64 .x23 (.Offset .x24 48#64),
   .moveWide .W64 .MOVZ .x28 0#16 0]

theorem request_bytes : request = requestOps := by decide +kernel

def commitTest := span 48 1
def commitTestOps : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x28 .x26 .LSL 0]

theorem commitTest_bytes : commitTest = commitTestOps := by decide +kernel

def commitExit := span 49 1
def commitExitOps : List Instr :=
  [.bCond .CS 40#64]

theorem commitExit_bytes : commitExit = commitExitOps := by decide +kernel

def commitArgs := span 50 5
def commitArgsOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 48#16 0,
   .dataProc3 .W64 .MADD .x0 .x28 .x9 .x19,
   .addSubImm .W64 .ADD .x9 .x24 2288#12 false,
   .str .X64 .x0 (.RegOffset .x9 .x28 .UXTX 3),
   .addSubImm .W64 .ADD .x1 .x24 96#12 false]

theorem commitArgs_bytes : commitArgs = commitArgsOps := by decide +kernel

def validateCall := span 55 1
theorem validateCall_bytes : validateCall = [callAt arm64ValidateCall arm64ValidateDelta] := by decide +kernel

def commitBad := span 56 1
def commitBadOps : List Instr :=
  [.cbz .W64 true .x0 304#64]

theorem commitBad_bytes : commitBad = commitBadOps := by decide +kernel

def commitNext := span 57 1
def commitNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x28 .x28 1#12 false]

theorem commitNext_bytes : commitNext = commitNextOps := by decide +kernel

def commitBack := span 58 1
def commitBackOps : List Instr :=
  [.b (-40#64)]

theorem commitBack_bytes : commitBack = commitBackOps := by decide +kernel

def startIndex := span 59 1
def startIndexOps : List Instr :=
  [.moveWide .W64 .MOVZ .x28 0#16 0]

theorem startIndex_bytes : startIndex = startIndexOps := by decide +kernel

def indexTest := span 60 1
def indexTestOps : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x28 .x27 .LSL 0]

theorem indexTest_bytes : indexTest = indexTestOps := by decide +kernel

def indexExit := span 61 1
def indexExitOps : List Instr :=
  [.bCond .CS 24#64]

theorem indexExit_bytes : indexExit = indexExitOps := by decide +kernel

def readIndex := span 62 2
def readIndexOps : List Instr :=
  [.ldr .W64 .X64 false .x9 (.RegOffset .x20 .x28 .UXTX 3),
   .addSubShift .W64 .SUBS .xzr .x9 .x26 .LSL 0]

theorem readIndex_bytes : readIndex = readIndexOps := by decide +kernel

def indexBad := span 64 1
def indexBadOps : List Instr :=
  [.bCond .CS 304#64]

theorem indexBad_bytes : indexBad = indexBadOps := by decide +kernel

def indexNext := span 65 1
def indexNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x28 .x28 1#12 false]

theorem indexNext_bytes : indexNext = indexNextOps := by decide +kernel

def indexBack := span 66 1
def indexBackOps : List Instr :=
  [.b (-24#64)]

theorem indexBack_bytes : indexBack = indexBackOps := by decide +kernel

def indicesArgs := span 67 2
def indicesArgsOps : List Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x21 .LSL 0,
   .addSubImm .W64 .ADD .x1 .x24 16#12 false]

theorem indicesArgs_bytes : indicesArgs = indicesArgsOps := by decide +kernel

def indicesCall := span 69 1
theorem indicesCall_bytes : indicesCall = [callAt arm64IndicesCall arm64IndicesDelta] := by decide +kernel

def indicesBad := span 70 1
def indicesBadOps : List Instr :=
  [.cbz .W64 true .x0 156#64]

theorem indicesBad_bytes : indicesBad = indicesBadOps := by decide +kernel

def startProof := span 71 1
def startProofOps : List Instr :=
  [.moveWide .W64 .MOVZ .x28 0#16 0]

theorem startProof_bytes : startProof = startProofOps := by decide +kernel

def proofTest := span 72 1
def proofTestOps : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x28 .x27 .LSL 0]

theorem proofTest_bytes : proofTest = proofTestOps := by decide +kernel

def proofExit := span 73 1
def proofExitOps : List Instr :=
  [.bCond .CS 32#64]

theorem proofExit_bytes : proofExit = proofExitOps := by decide +kernel

def proofArgs := span 74 3
def proofArgsOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 48#16 0,
   .dataProc3 .W64 .MADD .x0 .x28 .x9 .x23,
   .addSubImm .W64 .ADD .x1 .x24 96#12 false]

theorem proofArgs_bytes : proofArgs = proofArgsOps := by decide +kernel

def proofCall := span 77 1
theorem proofCall_bytes : proofCall = [callAt arm64ProofCall arm64ValidateDelta] := by decide +kernel

def proofBad := span 78 1
def proofBadOps : List Instr :=
  [.cbz .W64 true .x0 280#64]

theorem proofBad_bytes : proofBad = proofBadOps := by decide +kernel

def proofNext := span 79 1
def proofNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x28 .x28 1#12 false]

theorem proofNext_bytes : proofNext = proofNextOps := by decide +kernel

def proofBack := span 80 1
def proofBackOps : List Instr :=
  [.b (-32#64)]

theorem proofBack_bytes : proofBack = proofBackOps := by decide +kernel

def startCell := span 81 1
def startCellOps : List Instr :=
  [.moveWide .W64 .MOVZ .x28 0#16 0]

theorem startCell_bytes : startCell = startCellOps := by decide +kernel

def cellTest := span 82 1
def cellTestOps : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x28 .x27 .LSL 0]

theorem cellTest_bytes : cellTest = cellTestOps := by decide +kernel

def cellExit := span 83 1
def cellExitOps : List Instr :=
  [.bCond .CS 32#64]

theorem cellExit_bytes : cellExit = cellExitOps := by decide +kernel

def parseArgs := span 84 3
def parseArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x2 .x24 240#12 false,
   .addSubShift .W64 .ADD .x0 .x22 .x28 .LSL 11,
   .adr false .x1 3800#64]

theorem parseArgs_bytes : parseArgs = parseArgsOps := by decide +kernel

def parseCall := span 87 1
theorem parseCall_bytes : parseCall = [callAt arm64ParseCall arm64ParseDelta] := by decide +kernel

def cellBad := span 88 1
def cellBadOps : List Instr :=
  [.cbz .W64 true .x0 84#64]

theorem cellBad_bytes : cellBad = cellBadOps := by decide +kernel

def cellNext := span 89 1
def cellNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x28 .x28 1#12 false]

theorem cellNext_bytes : cellNext = cellNextOps := by decide +kernel

def cellBack := span 90 1
def cellBackOps : List Instr :=
  [.b (-32#64)]

theorem cellBack_bytes : cellBack = cellBackOps := by decide +kernel

def hashArgs := span 91 12
def hashArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x24 0#12 false,
   .addSubImm .W64 .ADD .x1 .x24 2288#12 false,
   .addSubShift .W64 .ADD .x1 .x1 .x26 .LSL 3,
   .addSubImm .W64 .ADD .x2 .x24 64#12 false,
   .ldr .W64 .X64 false .x9 (.Offset .x0 0#64),
   .ldr .W64 .X64 false .x10 (.Offset .x0 16#64),
   .moveWide .W64 .MOVZ .x11 48#16 0,
   .dataProc3 .W64 .MADD .x9 .x9 .x11 .xzr,
   .moveWide .W64 .MOVZ .x11 2112#16 0,
   .dataProc3 .W64 .MADD .x9 .x10 .x11 .x9,
   .addSubImm .W64 .ADD .x9 .x9 112#12 false,
   .str .X64 .x9 (.Offset .x1 0#64)]

theorem hashArgs_bytes : hashArgs = hashArgsOps := by decide +kernel

def hashCall := span 103 1
theorem hashCall_bytes : hashCall = [callAt arm64HashCall arm64HashDelta] := by decide +kernel

def hashBad := span 104 1
def hashBadOps : List Instr :=
  [.cbz .W64 true .x0 20#64]

theorem hashBad_bytes : hashBad = hashBadOps := by decide +kernel

def encodeArgs := span 105 2
def encodeArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x24 64#12 false,
   .addSubImm .W64 .ADD .x1 .x25 0#12 false]

theorem encodeArgs_bytes : encodeArgs = encodeArgsOps := by decide +kernel

def encodeCall := span 107 1
theorem encodeCall_bytes : encodeCall = [callAt arm64EncodeCall arm64EncodeDelta] := by decide +kernel

def success := span 108 1
def successOps : List Instr :=
  [.moveWide .W64 .MOVZ .x0 0#16 0]

theorem success_bytes : success = successOps := by decide +kernel

def finish := span 109 7
def finishOps : List Instr :=
  [.ldp .W64 false .x27 .x28 (.Offset .sp 80#64),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64#64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48#64),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .fp .lr (.PostIndex .sp 96#64),
   .ret .x30]

theorem finish_bytes : finish = finishOps := by decide +kernel

def shortSpace := span 116 8
def shortSpaceOps : List Instr :=
  [.moveWide .W64 .MOVZ .x0 1#16 0,
   .ldp .W64 false .x27 .x28 (.Offset .sp 80#64),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64#64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48#64),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .fp .lr (.PostIndex .sp 96#64),
   .ret .x30]

theorem shortSpace_bytes : shortSpace = shortSpaceOps := by decide +kernel

def mismatch := span 124 8
def mismatchOps : List Instr :=
  [.moveWide .W64 .MOVZ .x0 15#16 0,
   .ldp .W64 false .x27 .x28 (.Offset .sp 80#64),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64#64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48#64),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .fp .lr (.PostIndex .sp 96#64),
   .ret .x30]

theorem mismatch_bytes : mismatch = mismatchOps := by decide +kernel

def badCommit := span 132 8
def badCommitOps : List Instr :=
  [.moveWide .W64 .MOVZ .x0 13#16 0,
   .ldp .W64 false .x27 .x28 (.Offset .sp 80#64),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64#64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48#64),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .fp .lr (.PostIndex .sp 96#64),
   .ret .x30]

theorem badCommit_bytes : badCommit = badCommitOps := by decide +kernel

def badIndex := span 140 8
def badIndexOps : List Instr :=
  [.moveWide .W64 .MOVZ .x0 17#16 0,
   .ldp .W64 false .x27 .x28 (.Offset .sp 80#64),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64#64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48#64),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .fp .lr (.PostIndex .sp 96#64),
   .ret .x30]

theorem badIndex_bytes : badIndex = badIndexOps := by decide +kernel

def badProof := span 148 8
def badProofOps : List Instr :=
  [.moveWide .W64 .MOVZ .x0 14#16 0,
   .ldp .W64 false .x27 .x28 (.Offset .sp 80#64),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64#64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48#64),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .fp .lr (.PostIndex .sp 96#64),
   .ret .x30]

theorem badProof_bytes : badProof = badProofOps := by decide +kernel

theorem partition : span 0 156 =
    enter ++ capacity ++ sizeA ++ matchA ++ sizeB ++
    matchB ++ sizeC ++ matchC ++ request ++ commitTest ++
    commitExit ++ commitArgs ++ validateCall ++ commitBad ++ commitNext ++
    commitBack ++ startIndex ++ indexTest ++ indexExit ++ readIndex ++
    indexBad ++ indexNext ++ indexBack ++ indicesArgs ++ indicesCall ++
    indicesBad ++ startProof ++ proofTest ++ proofExit ++ proofArgs ++
    proofCall ++ proofBad ++ proofNext ++ proofBack ++ startCell ++
    cellTest ++ cellExit ++ parseArgs ++ parseCall ++ cellBad ++
    cellNext ++ cellBack ++ hashArgs ++ hashCall ++ hashBad ++
    encodeArgs ++ encodeCall ++ success ++ finish ++ shortSpace ++
    mismatch ++ badCommit ++ badIndex ++ badProof := by decide +kernel

end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
