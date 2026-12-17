import Proofs.KzgG1Lincomb.ARMFragments

namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Kzg.G1Lincomb.Image
open Arm64 (Instr)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def setupOps : List Instr :=
  [.stp .W64 .fp .lr (.PreIndex .sp (-96#64)),
   .addSubImm .W64 .ADD .fp .sp 0#12 false,
   .stp .W64 .x19 .x20 (.Offset .sp 16#64),
   .stp .W64 .x21 .x22 (.Offset .sp 32#64),
   .stp .W64 .x23 .x24 (.Offset .sp 48#64),
   .stp .W64 .x25 .x26 (.Offset .sp 64#64),
   .stp .W64 .x27 .x28 (.Offset .sp 80#64),
   .logicalShift .W64 .ORR .x19 .xzr .x4 .LSL 0,
   .logicalShift .W64 .ORR .x20 .xzr .x0 .LSL 0,
   .ldr .W64 .X64 false .x21 (.Offset .x2 0#64),
   .addSubImm .W64 .ADD .x22 .x3 8#12 false,
   .bitfield .W64 .UBFM .x9 .x21 59 58,
   .addSubShift .W64 .ADD .x23 .x22 .x9 .LSL 0,
   .moveWide .W64 .MOVZ .x10 37160#16 0,
   .addSubShift .W64 .ADD .x10 .x10 .x9 .LSL 0,
   .ldr .W64 .X64 false .x11 (.Offset .x3 0#64),
   .moveWide .W64 .MOVZ .x0 1#16 0,
   .addSubShift .W64 .SUBS .xzr .x11 .x10 .LSL 0,
   .bCond .CC 464#64]

theorem setup_bytes : setup = setupOps := by decide +kernel

def initStartOps : List Instr :=
  [.logicalShift .W64 .ORR .x27 .xzr .x1 .LSL 0,
   .adr false .x11 6672#64,
   .moveWide .W64 .MOVZ .x9 0#16 0]

theorem initStart_bytes : initStart = initStartOps := by decide +kernel

def initWordOps : List Instr :=
  [.ldr .W64 .X64 false .x10 (.RegOffset .x11 .x9 .UXTX 0),
   .str .X64 .x10 (.RegOffset .x19 .x9 .UXTX 0),
   .addSubImm .W64 .ADD .x9 .x9 8#12 false,
   .addSubImm .W64 .SUBS .xzr .x9 144#12 false,
   .bCond .CC (-16#64)]

theorem initWord_bytes : initWord = initWordOps := by decide +kernel

def initGuardOps : List Instr :=
  [.cbz .W64 false .x21 424#64]

theorem initGuard_bytes : initGuard = initGuardOps := by decide +kernel

def convertStartOps : List Instr :=
  [.moveWide .W64 .MOVZ .x24 0#16 0]

theorem convertStart_bytes : convertStart = convertStartOps := by decide +kernel

def convertArgsOps : List Instr :=
  [.addSubShift .W64 .ADD .x0 .x27 .x24 .LSL 5,
   .addSubShift .W64 .ADD .x1 .x22 .x24 .LSL 5]

theorem convertArgs_bytes : convertArgs = convertArgsOps := by decide +kernel

theorem canonicalCall_bytes : canonicalCall = [callAt 124 arm64CanonicalDelta] := by decide +kernel

def convertNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x24 .x24 1#12 false,
   .addSubShift .W64 .SUBS .xzr .x24 .x21 .LSL 0,
   .bCond .CC (-20#64)]

theorem convertNext_bytes : convertNext = convertNextOps := by decide +kernel

def scanStartOps : List Instr :=
  [.addSubImm .W64 .ADD .x27 .x23 9#12 true,
   .moveWide .W64 .MOVZ .x25 32#16 0]

theorem scanStart_bytes : scanStart = scanStartOps := by decide +kernel

def scanWindowOps : List Instr :=
  [.addSubImm .W64 .SUB .x25 .x25 1#12 false,
   .moveWide .W64 .MOVZ .x24 0#16 0]

theorem scanWindow_bytes : scanWindow = scanWindowOps := by decide +kernel

def scanDigitOps : List Instr :=
  [.addSubShift .W64 .ADD .x9 .x22 .x24 .LSL 5,
   .ldr .W32 .B8 false .x10 (.RegOffset .x9 .x25 .UXTX 0),
   .cbz .W64 true .x10 24#64]

theorem scanDigit_bytes : scanDigit = scanDigitOps := by decide +kernel

def scanNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x24 .x24 1#12 false,
   .addSubShift .W64 .SUBS .xzr .x24 .x21 .LSL 0,
   .bCond .CC (-20#64)]

theorem scanNext_bytes : scanNext = scanNextOps := by decide +kernel

def scanMoreOps : List Instr :=
  [.cbz .W64 true .x25 (-32#64)]

theorem scanMore_bytes : scanMore = scanMoreOps := by decide +kernel

def scanEndOps : List Instr :=
  [.b 348#64]

theorem scanEnd_bytes : scanEnd = scanEndOps := by decide +kernel

def clearStartOps : List Instr :=
  [.moveWide .W64 .MOVZ .x24 1#16 0,
   .adr false .x11 6560#64]

theorem clearStart_bytes : clearStart = clearStartOps := by decide +kernel

def clearArgsOps : List Instr :=
  [.moveWide .W64 .MOVZ .x12 144#16 0,
   .dataProc3 .W64 .MADD .x13 .x24 .x12 .x23,
   .moveWide .W64 .MOVZ .x9 0#16 0]

theorem clearArgs_bytes : clearArgs = clearArgsOps := by decide +kernel

def clearWordOps : List Instr :=
  [.ldr .W64 .X64 false .x10 (.RegOffset .x11 .x9 .UXTX 0),
   .str .X64 .x10 (.RegOffset .x13 .x9 .UXTX 0),
   .addSubImm .W64 .ADD .x9 .x9 8#12 false,
   .addSubImm .W64 .SUBS .xzr .x9 144#12 false,
   .bCond .CC (-16#64)]

theorem clearWord_bytes : clearWord = clearWordOps := by decide +kernel

def clearNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x24 .x24 1#12 false,
   .addSubImm .W64 .SUBS .xzr .x24 258#12 false,
   .bCond .CC (-40#64)]

theorem clearNext_bytes : clearNext = clearNextOps := by decide +kernel

def bucketStartOps : List Instr :=
  [.moveWide .W64 .MOVZ .x24 0#16 0]

theorem bucketStart_bytes : bucketStart = bucketStartOps := by decide +kernel

def bucketDigitOps : List Instr :=
  [.addSubShift .W64 .ADD .x9 .x22 .x24 .LSL 5,
   .ldr .W32 .B8 false .x10 (.RegOffset .x9 .x25 .UXTX 0),
   .cbz .W64 false .x10 52#64]

theorem bucketDigit_bytes : bucketDigit = bucketDigitOps := by decide +kernel

def bucketArgsOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 144#16 0,
   .dataProc3 .W64 .MADD .x0 .x10 .x9 .x23,
   .dataProc3 .W64 .MADD .x1 .x24 .x9 .x20,
   .logicalShift .W64 .ORR .x26 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x2 .xzr .x23 .LSL 0]

theorem bucketArgs_bytes : bucketArgs = bucketArgsOps := by decide +kernel

theorem bucketCall_bytes : bucketCall = [callAt 276 arm64AddDelta] := by decide +kernel

def bucketCopyOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 0#16 0]

theorem bucketCopy_bytes : bucketCopy = bucketCopyOps := by decide +kernel

def bucketWordOps : List Instr :=
  [.ldr .W64 .X64 false .x10 (.RegOffset .x23 .x9 .UXTX 0),
   .str .X64 .x10 (.RegOffset .x26 .x9 .UXTX 0),
   .addSubImm .W64 .ADD .x9 .x9 8#12 false,
   .addSubImm .W64 .SUBS .xzr .x9 144#12 false,
   .bCond .CC (-16#64)]

theorem bucketWord_bytes : bucketWord = bucketWordOps := by decide +kernel

def bucketNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x24 .x24 1#12 false,
   .addSubShift .W64 .SUBS .xzr .x24 .x21 .LSL 0,
   .bCond .CC (-68#64)]

theorem bucketNext_bytes : bucketNext = bucketNextOps := by decide +kernel

def runningStartOps : List Instr :=
  [.moveWide .W64 .MOVZ .x24 255#16 0]

theorem runningStart_bytes : runningStart = runningStartOps := by decide +kernel

def runningArgsOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 144#16 0,
   .logicalShift .W64 .ORR .x0 .xzr .x27 .LSL 0,
   .dataProc3 .W64 .MADD .x1 .x24 .x9 .x23,
   .logicalShift .W64 .ORR .x26 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x2 .xzr .x23 .LSL 0]

theorem runningArgs_bytes : runningArgs = runningArgsOps := by decide +kernel

theorem runningCall_bytes : runningCall = [callAt 340 arm64AddDelta] := by decide +kernel

def runningCopyOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 0#16 0]

theorem runningCopy_bytes : runningCopy = runningCopyOps := by decide +kernel

def runningWordOps : List Instr :=
  [.ldr .W64 .X64 false .x10 (.RegOffset .x23 .x9 .UXTX 0),
   .str .X64 .x10 (.RegOffset .x26 .x9 .UXTX 0),
   .addSubImm .W64 .ADD .x9 .x9 8#12 false,
   .addSubImm .W64 .SUBS .xzr .x9 144#12 false,
   .bCond .CC (-16#64)]

theorem runningWord_bytes : runningWord = runningWordOps := by decide +kernel

def partialArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x27 144#12 false,
   .logicalShift .W64 .ORR .x1 .xzr .x27 .LSL 0,
   .logicalShift .W64 .ORR .x26 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x2 .xzr .x23 .LSL 0]

theorem partialArgs_bytes : partialArgs = partialArgsOps := by decide +kernel

theorem partialCall_bytes : partialCall = [callAt 384 arm64AddDelta] := by decide +kernel

def partialCopyOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 0#16 0]

theorem partialCopy_bytes : partialCopy = partialCopyOps := by decide +kernel

def partialWordOps : List Instr :=
  [.ldr .W64 .X64 false .x10 (.RegOffset .x23 .x9 .UXTX 0),
   .str .X64 .x10 (.RegOffset .x26 .x9 .UXTX 0),
   .addSubImm .W64 .ADD .x9 .x9 8#12 false,
   .addSubImm .W64 .SUBS .xzr .x9 144#12 false,
   .bCond .CC (-16#64)]

theorem partialWord_bytes : partialWord = partialWordOps := by decide +kernel

def runningNextOps : List Instr :=
  [.addSubImm .W64 .SUB .x24 .x24 1#12 false,
   .cbz .W64 true .x24 (-96#64)]

theorem runningNext_bytes : runningNext = runningNextOps := by decide +kernel

def totalArgsOps : List Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0,
   .addSubImm .W64 .ADD .x1 .x27 144#12 false,
   .logicalShift .W64 .ORR .x26 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x2 .xzr .x23 .LSL 0]

theorem totalArgs_bytes : totalArgs = totalArgsOps := by decide +kernel

theorem totalCall_bytes : totalCall = [callAt 436 arm64AddDelta] := by decide +kernel

def totalCopyOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 0#16 0]

theorem totalCopy_bytes : totalCopy = totalCopyOps := by decide +kernel

def totalWordOps : List Instr :=
  [.ldr .W64 .X64 false .x10 (.RegOffset .x23 .x9 .UXTX 0),
   .str .X64 .x10 (.RegOffset .x26 .x9 .UXTX 0),
   .addSubImm .W64 .ADD .x9 .x9 8#12 false,
   .addSubImm .W64 .SUBS .xzr .x9 144#12 false,
   .bCond .CC (-16#64)]

theorem totalWord_bytes : totalWord = totalWordOps := by decide +kernel

def totalGuardOps : List Instr :=
  [.cbz .W64 false .x25 68#64]

theorem totalGuard_bytes : totalGuard = totalGuardOps := by decide +kernel

def twiceStartOps : List Instr :=
  [.addSubImm .W64 .SUB .x25 .x25 1#12 false,
   .moveWide .W64 .MOVZ .x24 8#16 0]

theorem twiceStart_bytes : twiceStart = twiceStartOps := by decide +kernel

def twiceArgsOps : List Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr .x19 .LSL 0,
   .logicalShift .W64 .ORR .x26 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x2 .xzr .x23 .LSL 0]

theorem twiceArgs_bytes : twiceArgs = twiceArgsOps := by decide +kernel

theorem twiceCall_bytes : twiceCall = [callAt 492 arm64AddDelta] := by decide +kernel

def twiceCopyOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 0#16 0]

theorem twiceCopy_bytes : twiceCopy = twiceCopyOps := by decide +kernel

def twiceWordOps : List Instr :=
  [.ldr .W64 .X64 false .x10 (.RegOffset .x23 .x9 .UXTX 0),
   .str .X64 .x10 (.RegOffset .x26 .x9 .UXTX 0),
   .addSubImm .W64 .ADD .x9 .x9 8#12 false,
   .addSubImm .W64 .SUBS .xzr .x9 144#12 false,
   .bCond .CC (-16#64)]

theorem twiceWord_bytes : twiceWord = twiceWordOps := by decide +kernel

def twiceNextOps : List Instr :=
  [.addSubImm .W64 .SUB .x24 .x24 1#12 false,
   .cbz .W64 true .x24 (-48#64)]

theorem twiceNext_bytes : twiceNext = twiceNextOps := by decide +kernel

def restartOps : List Instr :=
  [.b (-340#64)]

theorem restart_bytes : restart = restartOps := by decide +kernel

def successOps : List Instr :=
  [.moveWide .W64 .MOVZ .x0 0#16 0]

theorem success_bytes : success = successOps := by decide +kernel

def leaveOps : List Instr :=
  [.ldp .W64 false .x27 .x28 (.Offset .sp 80#64),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64#64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48#64),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .fp .lr (.PostIndex .sp 96#64),
   .ret .x30]

theorem leave_bytes : leave = leaveOps := by decide +kernel

end Crypto.Kzg.G1Lincomb.ARM64
