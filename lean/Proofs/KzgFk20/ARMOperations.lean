import Proofs.KzgFk20.ARMFragments

namespace Crypto.Kzg.Fk20.ARM64
open Crypto.Kzg.Fk20.Image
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
   .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR .x21 .xzr .x2 .LSL 0,
   .logicalShift .W64 .ORR .x22 .xzr .x3 .LSL 0,
   .logicalShift .W64 .ORR .x23 .xzr .x4 .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0,
   .addSubImm .W64 .ADD .x1 .x21 0#12 false,
   .addSubImm .W64 .ADD .x2 .x1 64#12 true,
   .logicalShift .W64 .ORR .x3 .xzr .x22 .LSL 0]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem extendedCall_bytes : extendedCall = [callAt 64 arm64ExtendedDelta] := by decide +kernel

def shiftStartOps : List Instr :=
  [.addSubImm .W64 .ADD .x24 .x21 128#12 true,
   .addSubImm .W64 .ADD .x24 .x24 0#12 false,
   .moveWide .W64 .MOVZ .x25 1#16 0]

theorem shiftStart_bytes : shiftStart = shiftStartOps := by decide +kernel

def linearArgsOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 144#16 0,
   .addSubImm .W64 .SUB .x10 .x25 1#12 false,
   .dataProc3 .W64 .MADD .x0 .x10 .x9 .x24,
   .addSubImm .W64 .ADD .x1 .x19 144#12 true,
   .addSubShift .W64 .ADD .x2 .x20 .x25 .LSL 11,
   .moveWide .W64 .MOVZ .x3 4096#16 0,
   .addSubShift .W64 .SUB .x3 .x3 .x25 .LSL 6,
   .addSubImm .W64 .ADD .x4 .x21 134#12 true,
   .str .X64 .x3 (.Offset .x4 0#64),
   .moveWide .W64 .MOVZ .x10 37160#16 0,
   .addSubShift .W64 .ADD .x10 .x10 .x3 .LSL 5,
   .str .X64 .x10 (.Offset .x4 8#64),
   .logicalShift .W64 .ORR .x9 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr .x2 .LSL 0,
   .logicalShift .W64 .ORR .x2 .xzr .x4 .LSL 0,
   .addSubImm .W64 .ADD .x3 .x4 8#12 false,
   .logicalShift .W64 .ORR .x4 .xzr .x9 .LSL 0]

theorem linearArgs_bytes : linearArgs = linearArgsOps := by decide +kernel

theorem linearCall_bytes : linearCall = [callAt 152 arm64LincombDelta] := by decide +kernel

def linearNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x25 .x25 1#12 false,
   .addSubImm .W64 .SUBS .xzr .x25 64#12 false,
   .bCond .CC (-84#64)]

theorem linearNext_bytes : linearNext = linearNextOps := by decide +kernel

def padStartOps : List Instr :=
  [.moveWide .W64 .MOVZ .x25 63#16 0]

theorem padStart_bytes : padStart = padStartOps := by decide +kernel

def padOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 144#16 0,
   .dataProc3 .W64 .MADD .x13 .x25 .x9 .x24,
   .adr false .x11 6068#64,
   .addSubImm .W64 .ADD .x11 .x11 56#12 false,
   .addSubImm .W64 .ADD .x12 .x13 0#12 false,
   .ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64),
   .ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64),
   .ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64),
   .adr false .x11 6032#64,
   .addSubImm .W64 .ADD .x11 .x11 56#12 false,
   .addSubImm .W64 .ADD .x12 .x13 48#12 false,
   .ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64),
   .ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64),
   .ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64),
   .addSubImm .W64 .ADD .x12 .x13 96#12 false,
   .stp .W64 .xzr .xzr (.PostIndex .x12 16#64),
   .stp .W64 .xzr .xzr (.PostIndex .x12 16#64),
   .stp .W64 .xzr .xzr (.PostIndex .x12 16#64)]

theorem pad_bytes : pad = padOps := by decide +kernel

def padNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x25 .x25 1#12 false,
   .addSubImm .W64 .SUBS .xzr .x25 128#12 false,
   .bCond .CC (-104#64)]

theorem padNext_bytes : padNext = padNextOps := by decide +kernel

def rootsArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x21 132#12 true,
   .addSubImm .W64 .ADD .x0 .x0 2048#12 false,
   .logicalShift .W64 .ORR .x1 .xzr .x0 .LSL 0,
   .adr false .x0 4884#64]

theorem rootsArgs_bytes : rootsArgs = rootsArgsOps := by decide +kernel

theorem rootsCall_bytes : rootsCall = [callAt 296 arm64RootsDelta] := by decide +kernel

def fftArgsOps : List Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x24 .LSL 0,
   .adr false .x1 15792#64,
   .addSubImm .W64 .ADD .x2 .x21 132#12 true,
   .addSubImm .W64 .ADD .x2 .x2 2048#12 false]

theorem fftArgs_bytes : fftArgs = fftArgsOps := by decide +kernel

theorem fftCall_bytes : fftCall = [callAt 316 arm64FftDelta] := by decide +kernel

def reversalArgsOps : List Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x24 .LSL 0,
   .adr false .x1 15772#64,
   .adr false .x2 15800#64]

theorem reversalArgs_bytes : reversalArgs = reversalArgsOps := by decide +kernel

theorem reversalCall_bytes : reversalCall = [callAt 332 arm64ReversalDelta] := by decide +kernel

def proofStartOps : List Instr :=
  [.moveWide .W64 .MOVZ .x25 0#16 0]

theorem proofStart_bytes : proofStart = proofStartOps := by decide +kernel

def compressArgsOps : List Instr :=
  [.moveWide .W64 .MOVZ .x9 144#16 0,
   .dataProc3 .W64 .MADD .x0 .x25 .x9 .x24,
   .moveWide .W64 .MOVZ .x9 48#16 0,
   .dataProc3 .W64 .MADD .x1 .x25 .x9 .x23]

theorem compressArgs_bytes : compressArgs = compressArgsOps := by decide +kernel

theorem compressCall_bytes : compressCall = [callAt 356 arm64CompressDelta] := by decide +kernel

def compressNextOps : List Instr :=
  [.addSubImm .W64 .ADD .x25 .x25 1#12 false,
   .addSubImm .W64 .SUBS .xzr .x25 128#12 false,
   .bCond .CC (-28#64)]

theorem compressNext_bytes : compressNext = compressNextOps := by decide +kernel

def leaveOps : List Instr :=
  [.ldp .W64 false .x27 .x28 (.Offset .sp 80#64),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64#64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48#64),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .fp .lr (.PostIndex .sp 96#64),
   .ret .x30]

theorem leave_bytes : leave = leaveOps := by decide +kernel

end Crypto.Kzg.Fk20.ARM64
