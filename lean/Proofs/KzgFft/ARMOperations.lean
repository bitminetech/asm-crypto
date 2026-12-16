import Proofs.KzgFft.ARMFragments

namespace Crypto.Kzg.Fft.ARM64
open Crypto.Kzg.Fft.Image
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
   .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
   .ldr .W64 .X64 false .x20 (.Offset .x1 0#64),
   .logicalShift .W64 .ORR .x21 .xzr .x2 .LSL 0,
   .ldr .W64 .X64 false .x22 (.Offset .x3 0#64),
   .adr false .x2 24952#64]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem reversalCall_bytes : reversalCall = [callAt 52 arm64ReversalDelta] := by decide +kernel

def startOps : List Instr :=
  [.moveWide .W64 .MOVZ .x23 0#16 0,
   .bitfield .W64 .UBFM .x24 .x20 1 63]

theorem start_bytes : start = startOps := by decide +kernel

def stageGuardOps : List Instr :=
  [.cbz .W64 false .x24 172#64]

theorem stageGuard_bytes : stageGuard = stageGuardOps := by decide +kernel

def resetOps : List Instr :=
  [.moveWide .W64 .MOVZ .x25 0#16 0]

theorem reset_bytes : reset = resetOps := by decide +kernel

def indicesOps : List Instr :=
  [.dataProc2 .W64 .LSRV .x9 .x25 .x23,
   .moveWide .W64 .MOVZ .x10 1#16 0,
   .dataProc2 .W64 .LSLV .x10 .x10 .x23,
   .addSubImm .W64 .SUB .x10 .x10 1#12 false,
   .logicalShift .W64 .AND .x10 .x25 .x10 .LSL 0,
   .addSubImm .W64 .ADD .x11 .x23 1#12 false,
   .dataProc2 .W64 .LSLV .x9 .x9 .x11,
   .addSubShift .W64 .ADD .x26 .x9 .x10 .LSL 0,
   .moveWide .W64 .MOVZ .x11 1#16 0,
   .dataProc2 .W64 .LSLV .x11 .x11 .x23,
   .addSubShift .W64 .ADD .x27 .x26 .x11 .LSL 0,
   .dataProc3 .W64 .MADD .x12 .x24 .x10 .xzr]

theorem indices_bytes : indices = indicesOps := by decide +kernel

def directionOps : List Instr :=
  [.cbz .W64 false .x22 16#64]

theorem direction_bytes : direction = directionOps := by decide +kernel

def invertIndexOps : List Instr :=
  [.addSubImm .W64 .SUB .x13 .x20 1#12 false,
   .addSubShift .W64 .SUB .x12 .x20 .x12 .LSL 0,
   .logicalShift .W64 .AND .x12 .x12 .x13 .LSL 0]

theorem invertIndex_bytes : invertIndex = invertIndexOps := by decide +kernel

def productArgsOps : List Instr :=
  [.addSubShift .W64 .ADD .x0 .x19 .x27 .LSL 5,
   .addSubShift .W64 .ADD .x1 .x21 .x12 .LSL 5,
   .addSubImm .W64 .ADD .x2 .sp 0#12 false]

theorem productArgs_bytes : productArgs = productArgsOps := by decide +kernel

theorem productCall_bytes : productCall = [callAt 148 arm64MulDelta] := by decide +kernel

def diffArgsOps : List Instr :=
  [.addSubShift .W64 .ADD .x0 .x19 .x26 .LSL 5,
   .addSubImm .W64 .ADD .x1 .sp 0#12 false,
   .addSubShift .W64 .ADD .x2 .x19 .x27 .LSL 5]

theorem diffArgs_bytes : diffArgs = diffArgsOps := by decide +kernel

theorem diffCall_bytes : diffCall = [callAt 164 arm64SubDelta] := by decide +kernel

def sumArgsOps : List Instr :=
  [.addSubShift .W64 .ADD .x0 .x19 .x26 .LSL 5,
   .addSubImm .W64 .ADD .x1 .sp 0#12 false,
   .addSubImm .W64 .ADD .x2 .sp 32#12 false]

theorem sumArgs_bytes : sumArgs = sumArgsOps := by decide +kernel

theorem sumCall_bytes : sumCall = [callAt 180 arm64AddDelta] := by decide +kernel

def copyOps : List Instr :=
  [.addSubShift .W64 .ADD .x13 .x19 .x26 .LSL 5,
   .addSubImm .W64 .ADD .x11 .sp 32#12 false,
   .addSubImm .W64 .ADD .x12 .x13 0#12 false,
   .ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64),
   .ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64)]

theorem copy_bytes : copy = copyOps := by decide +kernel

def pairNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x25 .x25 1#12 false,
   .addSubShift .W64 .SUBS .xzr .x25 .x20 .LSR 1,
   .bCond .CC (-148#64)]

theorem pairNext_bytes : pairNext = pairNextOps := by decide +kernel

def stageNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x23 .x23 1#12 false,
   .bitfield .W64 .UBFM .x24 .x24 1 63,
   .b (-168#64)]

theorem stageNext_bytes : stageNext = stageNextOps := by decide +kernel

def inverseGuardOps : List Instr :=
  [.cbz .W64 false .x22 96#64]

theorem inverseGuard_bytes : inverseGuard = inverseGuardOps := by decide +kernel

def halfWriteOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 63#16 0,
   .addSubShift .W64 .SUB .x9 .x9 .x23 .LSL 0,
   .moveWide .W64 .MOVZ .x10 1#16 0,
   .dataProc2 .W64 .LSLV .x10 .x10 .x9,
   .stp .W64 .xzr .xzr (.Offset .sp 0#64),
   .stp .W64 .xzr .x10 (.Offset .sp 16#64)]

theorem halfWrite_bytes : halfWrite = halfWriteOps := by decide +kernel

def doubleArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0#12 false,
   .addSubImm .W64 .ADD .x1 .sp 0#12 false,
   .addSubImm .W64 .ADD .x2 .sp 32#12 false]

theorem doubleArgs_bytes : doubleArgs = doubleArgsOps := by decide +kernel

theorem doubleCall_bytes : doubleCall = [callAt 276 arm64AddDelta] := by decide +kernel

def scaleStartOps : List Instr :=
  [.moveWide .W64 .MOVZ .x25 0#16 0]

theorem scaleStart_bytes : scaleStart = scaleStartOps := by decide +kernel

def scaleArgsOps : List Instr :=
  [.addSubShift .W64 .ADD .x0 .x19 .x25 .LSL 5,
   .addSubImm .W64 .ADD .x1 .sp 32#12 false,
   .addSubImm .W64 .ADD .x2 .sp 0#12 false]

theorem scaleArgs_bytes : scaleArgs = scaleArgsOps := by decide +kernel

theorem scaleCall_bytes : scaleCall = [callAt 296 arm64MulDelta] := by decide +kernel

def scaleCopyOps : List Instr :=
  [.addSubShift .W64 .ADD .x9 .x19 .x25 .LSL 5,
   .ldp .W64 false .x10 .x11 (.Offset .sp 0#64),
   .ldp .W64 false .x12 .x13 (.Offset .sp 16#64),
   .stp .W64 .x10 .x11 (.Offset .x9 0#64),
   .stp .W64 .x12 .x13 (.Offset .x9 16#64)]

theorem scaleCopy_bytes : scaleCopy = scaleCopyOps := by decide +kernel

def scaleNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x25 .x25 1#12 false,
   .addSubShift .W64 .SUBS .xzr .x25 .x20 .LSL 0,
   .bCond .CC (-44#64)]

theorem scaleNext_bytes : scaleNext = scaleNextOps := by decide +kernel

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

end Crypto.Kzg.Fft.ARM64
