import Proofs.KzgG1Fft.ARMFragments

namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Kzg.G1Fft.Image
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
   .addSubImm .W64 .SUB .sp .sp 320#12 false,
   .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
   .ldr .W64 .X64 false .x20 (.Offset .x1 0#64),
   .logicalShift .W64 .ORR .x21 .xzr .x2 .LSL 0,
   .addSubImm .W64 .ADD .x22 .sp 0#12 false,
   .adr false .x2 16352#64]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem reversalCall_bytes : reversalCall = [callAt 52 arm64ReversalDelta] := by decide +kernel

def startOps : List Instr :=
  [.moveWide .W64 .MOVZ .x23 1#16 0,
   .bitfield .W64 .UBFM .x24 .x20 1 63]

theorem start_bytes : start = startOps := by decide +kernel

def stageGuardOps : List Instr :=
  [.cbz .W64 false .x24 168#64]

theorem stageGuard_bytes : stageGuard = stageGuardOps := by decide +kernel

def resetOps : List Instr :=
  [.moveWide .W64 .MOVZ .x25 0#16 0]

theorem reset_bytes : reset = resetOps := by decide +kernel

def indicesOps : List Instr :=
  [.addSubImm .W64 .SUB .x10 .x23 1#12 false,
   .logicalShift .W64 .AND .x10 .x25 .x10 .LSL 0,
   .addSubShift .W64 .ADD .x26 .x25 .x25 .LSL 0,
   .addSubShift .W64 .SUB .x26 .x26 .x10 .LSL 0,
   .addSubShift .W64 .ADD .x27 .x26 .x23 .LSL 0,
   .dataProc3 .W64 .MADD .x12 .x24 .x10 .xzr,
   .addSubImm .W64 .ADD .x1 .x22 288#12 false,
   .addSubShift .W64 .ADD .x0 .x21 .x12 .LSL 5]

theorem indices_bytes : indices = indicesOps := by decide +kernel

theorem canonicalCall_bytes : canonicalCall = [callAt 104 arm64CanonicalDelta] := by decide +kernel

def productArgsOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 144#16 0,
   .dataProc3 .W64 .MADD .x26 .x26 .x9 .x19,
   .dataProc3 .W64 .MADD .x27 .x27 .x9 .x19,
   .addSubImm .W64 .ADD .x0 .x27 0#12 false,
   .addSubImm .W64 .ADD .x1 .x22 288#12 false,
   .addSubImm .W64 .ADD .x2 .x22 0#12 false]

theorem productArgs_bytes : productArgs = productArgsOps := by decide +kernel

theorem productCall_bytes : productCall = [callAt 132 arm64MulDelta] := by decide +kernel

def negArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x22 0#12 false,
   .addSubImm .W64 .ADD .x1 .x22 144#12 false]

theorem negArgs_bytes : negArgs = negArgsOps := by decide +kernel

theorem negCall_bytes : negCall = [callAt 144 arm64NegDelta] := by decide +kernel

def diffArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x26 0#12 false,
   .addSubImm .W64 .ADD .x1 .x22 144#12 false,
   .addSubImm .W64 .ADD .x2 .x27 0#12 false]

theorem diffArgs_bytes : diffArgs = diffArgsOps := by decide +kernel

theorem diffCall_bytes : diffCall = [callAt 160 arm64AddDelta] := by decide +kernel

def sumArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x26 0#12 false,
   .addSubImm .W64 .ADD .x1 .x22 0#12 false,
   .addSubImm .W64 .ADD .x2 .x22 144#12 false]

theorem sumArgs_bytes : sumArgs = sumArgsOps := by decide +kernel

theorem sumCall_bytes : sumCall = [callAt 176 arm64AddDelta] := by decide +kernel

def copyStartOps : List Instr :=
  [.addSubImm .W64 .ADD .x9 .x22 144#12 false,
   .moveWide .W64 .MOVZ .x10 0#16 0]

theorem copyStart_bytes : copyStart = copyStartOps := by decide +kernel

def copyOps : List Instr :=
  [.ldr .W64 .X64 false .x11 (.RegOffset .x9 .x10 .UXTX 0),
   .str .X64 .x11 (.RegOffset .x26 .x10 .UXTX 0),
   .addSubImm .W64 .ADD .x10 .x10 8#12 false,
   .addSubImm .W64 .SUBS .xzr .x10 144#12 false,
   .bCond .CC (-16#64)]

theorem copy_bytes : copy = copyOps := by decide +kernel

def pairNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x25 .x25 1#12 false,
   .addSubShift .W64 .SUBS .xzr .x25 .x20 .LSR 1,
   .bCond .CC (-144#64)]

theorem pairNext_bytes : pairNext = pairNextOps := by decide +kernel

def stageNextOps : List Instr :=
  [.addSubShift .W64 .ADD .x23 .x23 .x23 .LSL 0,
   .bitfield .W64 .UBFM .x24 .x24 1 63,
   .b (-164#64)]

theorem stageNext_bytes : stageNext = stageNextOps := by decide +kernel

def leaveOps : List Instr :=
  [.moveWide .W64 .MOVZ .x0 0#16 0,
   .addSubImm .W64 .ADD .sp .sp 320#12 false,
   .ldp .W64 false .x27 .x28 (.Offset .sp 80#64),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64#64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48#64),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .fp .lr (.PostIndex .sp 96#64),
   .ret .x30]

theorem leave_bytes : leave = leaveOps := by decide +kernel

end Crypto.Kzg.G1Fft.ARM64
