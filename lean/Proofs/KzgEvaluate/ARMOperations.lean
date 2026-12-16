import Proofs.KzgEvaluate.ARMFragments

namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Kzg.Evaluate.Image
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
   .addSubImm .W64 .SUB .sp .sp 64#12 false,
   .logicalShift .W64 .ORR .x19 .xzr .x3 .LSL 0,
   .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR .x21 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x22 .xzr .x2 .LSL 0,
   .addSubImm .W64 .ADD .x23 .x22 32#12 true,
   .addSubImm .W64 .ADD .x24 .x22 64#12 true,
   .logicalShift .W64 .ORR .x0 .xzr .x22 .LSL 0]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem domainCall_bytes : domainCall = [callAt 60 arm64DomainDelta] := by decide +kernel

def startOps : List Instr :=
  [.moveWide .W64 .MOVZ .x25 0#16 0]

theorem start_bytes : start = startOps := by decide +kernel

def compareOps : List Instr :=
  [.addSubShift .W64 .ADD .x26 .x22 .x25 .LSL 5,
   .addSubImm .W64 .ADD .x13 .x26 0#12 false,
   .addSubImm .W64 .ADD .x14 .x21 0#12 false,
   .moveWide .W64 .MOVZ .x15 0#16 0,
   .ldp .W64 false .x9 .x10 (.PostIndex .x13 16#64),
   .ldp .W64 false .x11 .x12 (.PostIndex .x14 16#64),
   .logicalShift .W64 .EOR .x9 .x9 .x11 .LSL 0,
   .logicalShift .W64 .EOR .x10 .x10 .x12 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x9 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x10 .LSL 0,
   .ldp .W64 false .x9 .x10 (.PostIndex .x13 16#64),
   .ldp .W64 false .x11 .x12 (.PostIndex .x14 16#64),
   .logicalShift .W64 .EOR .x9 .x9 .x11 .LSL 0,
   .logicalShift .W64 .EOR .x10 .x10 .x12 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x9 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x10 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x15 0#12 false,
   .bCond .NE 36#64]

theorem compare_bytes : compare = compareOps := by decide +kernel

def hitCopyOps : List Instr :=
  [.addSubShift .W64 .ADD .x9 .x20 .x25 .LSL 5,
   .addSubImm .W64 .ADD .x11 .x9 0#12 false,
   .addSubImm .W64 .ADD .x12 .x19 0#12 false,
   .ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64),
   .ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64)]

theorem hitCopy_bytes : hitCopy = hitCopyOps := by decide +kernel

def hitExitOps : List Instr :=
  [.b 252#64]

theorem hitExit_bytes : hitExit = hitExitOps := by decide +kernel

def scanNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x25 .x25 1#12 false,
   .addSubImm .W64 .SUBS .xzr .x25 1#12 true,
   .bCond .CC (-112#64)]

theorem scanNext_bytes : scanNext = scanNextOps := by decide +kernel

def rewindOps : List Instr :=
  [.moveWide .W64 .MOVZ .x25 0#16 0]

theorem rewind_bytes : rewind = rewindOps := by decide +kernel

def subArgsOps : List Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x21 .LSL 0,
   .addSubShift .W64 .ADD .x1 .x22 .x25 .LSL 5,
   .addSubShift .W64 .ADD .x2 .x23 .x25 .LSL 5]

theorem subArgs_bytes : subArgs = subArgsOps := by decide +kernel

theorem subCall_bytes : subCall = [callAt 200 arm64SubDelta] := by decide +kernel

def nextOps : List Instr :=
  [.addSubImm .W64 .ADD .x25 .x25 1#12 false,
   .addSubImm .W64 .SUBS .xzr .x25 1#12 true,
   .bCond .CC (-24#64)]

theorem next_bytes : next = nextOps := by decide +kernel

def batchArgsOps : List Instr :=
  [.logicalShift .W64 .ORR .x2 .xzr .x24 .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr .x23 .LSL 0,
   .adr false .x1 10000#64]

theorem batchArgs_bytes : batchArgs = batchArgsOps := by decide +kernel

theorem batchCall_bytes : batchCall = [callAt 228 arm64BatchDelta] := by decide +kernel

def clearOps : List Instr :=
  [.addSubImm .W64 .ADD .x12 .x19 0#12 false,
   .stp .W64 .xzr .xzr (.PostIndex .x12 16#64),
   .stp .W64 .xzr .xzr (.PostIndex .x12 16#64),
   .moveWide .W64 .MOVZ .x25 0#16 0]

theorem clear_bytes : clear = clearOps := by decide +kernel

def scaleArgsOps : List Instr :=
  [.addSubShift .W64 .ADD .x0 .x20 .x25 .LSL 5,
   .addSubShift .W64 .ADD .x1 .x22 .x25 .LSL 5,
   .addSubImm .W64 .ADD .x2 .sp 0#12 false]

theorem scaleArgs_bytes : scaleArgs = scaleArgsOps := by decide +kernel

theorem scaleCall_bytes : scaleCall = [callAt 260 arm64MulDelta] := by decide +kernel

def weightArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0#12 false,
   .addSubShift .W64 .ADD .x1 .x24 .x25 .LSL 5,
   .addSubImm .W64 .ADD .x2 .sp 32#12 false]

theorem weightArgs_bytes : weightArgs = weightArgsOps := by decide +kernel

theorem weightCall_bytes : weightCall = [callAt 276 arm64MulDelta] := by decide +kernel

def addArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x19 0#12 false,
   .addSubImm .W64 .ADD .x1 .sp 32#12 false,
   .addSubImm .W64 .ADD .x2 .sp 0#12 false]

theorem addArgs_bytes : addArgs = addArgsOps := by decide +kernel

theorem addCall_bytes : addCall = [callAt 292 arm64AddDelta] := by decide +kernel

def copyOps : List Instr :=
  [.addSubImm .W64 .ADD .x11 .sp 0#12 false,
   .addSubImm .W64 .ADD .x12 .x19 0#12 false,
   .ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64),
   .ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64)]

theorem copy_bytes : copy = copyOps := by decide +kernel

def advanceOps : List Instr :=
  [.addSubImm .W64 .ADD .x25 .x25 1#12 false,
   .addSubImm .W64 .SUBS .xzr .x25 1#12 true,
   .bCond .CC (-80#64)]

theorem advance_bytes : advance = advanceOps := by decide +kernel

def exponentOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 4096#16 0,
   .stp .W64 .x9 .xzr (.Offset .sp 32#64),
   .stp .W64 .xzr .xzr (.Offset .sp 48#64)]

theorem exponent_bytes : exponent = exponentOps := by decide +kernel

def powerArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x21 0#12 false,
   .addSubImm .W64 .ADD .x1 .sp 32#12 false,
   .addSubImm .W64 .ADD .x2 .sp 0#12 false]

theorem powerArgs_bytes : powerArgs = powerArgsOps := by decide +kernel

theorem powerCall_bytes : powerCall = [callAt 356 arm64PowerDelta] := by decide +kernel

def minusArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0#12 false,
   .logicalShift .W64 .ORR .x1 .xzr .x22 .LSL 0,
   .addSubImm .W64 .ADD .x2 .sp 32#12 false]

theorem minusArgs_bytes : minusArgs = minusArgsOps := by decide +kernel

theorem minusCall_bytes : minusCall = [callAt 372 arm64SubDelta] := by decide +kernel

def factorArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x19 0#12 false,
   .addSubImm .W64 .ADD .x1 .sp 32#12 false,
   .addSubImm .W64 .ADD .x2 .sp 0#12 false]

theorem factorArgs_bytes : factorArgs = factorArgsOps := by decide +kernel

theorem factorCall_bytes : factorCall = [callAt 388 arm64MulDelta] := by decide +kernel

def reciprocalOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 16#16 48,
   .stp .W64 .xzr .xzr (.Offset .sp 32#64),
   .stp .W64 .xzr .x9 (.Offset .sp 48#64)]

theorem reciprocal_bytes : reciprocal = reciprocalOps := by decide +kernel

def finishArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0#12 false,
   .addSubImm .W64 .ADD .x1 .sp 32#12 false,
   .addSubImm .W64 .ADD .x2 .x19 0#12 false]

theorem finishArgs_bytes : finishArgs = finishArgsOps := by decide +kernel

theorem finishCall_bytes : finishCall = [callAt 416 arm64MulDelta] := by decide +kernel

def leaveOps : List Instr :=
  [.moveWide .W64 .MOVZ .x0 0#16 0,
   .addSubImm .W64 .ADD .sp .sp 64#12 false,
   .ldp .W64 false .x27 .x28 (.Offset .sp 80#64),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64#64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48#64),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .fp .lr (.PostIndex .sp 96#64),
   .ret .x30]

theorem leave_bytes : leave = leaveOps := by decide +kernel

end Crypto.Kzg.Evaluate.ARM64
