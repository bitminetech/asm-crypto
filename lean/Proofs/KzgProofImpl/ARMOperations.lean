import Proofs.KzgProofImpl.ARMFragments

namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Kzg.ProofImpl.Image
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
   .logicalShift .W64 .ORR .x24 .xzr .x5 .LSL 0,
   .logicalShift .W64 .ORR .x3 .xzr .x24 .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr .x20 .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr .x21 .LSL 0,
   .addSubImm .W64 .ADD .x2 .x22 160#12 true,
   .moveWide .W64 .MOVZ .x9 6#16 16,
   .str .X64 .x9 (.Offset .x2 0#64)]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem evaluateCall_bytes : evaluateCall = [callAt 76 arm64EvaluateDelta] := by decide +kernel

def domainArgsOps : List Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x22 .LSL 0]

theorem domainArgs_bytes : domainArgs = domainArgsOps := by decide +kernel

theorem domainCall_bytes : domainCall = [callAt 84 arm64DomainDelta] := by decide +kernel

def startOps : List Instr :=
  [.moveWide .W64 .MOVZ .x25 0#16 0]

theorem start_bytes : start = startOps := by decide +kernel

def shiftArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x9 .x22 32#12 true,
   .addSubShift .W64 .ADD .x0 .x20 .x25 .LSL 5,
   .logicalShift .W64 .ORR .x1 .xzr .x24 .LSL 0,
   .addSubShift .W64 .ADD .x2 .x9 .x25 .LSL 5]

theorem shiftArgs_bytes : shiftArgs = shiftArgsOps := by decide +kernel

theorem shiftCall_bytes : shiftCall = [callAt 108 arm64SubDelta] := by decide +kernel

def denArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x9 .x22 64#12 true,
   .addSubShift .W64 .ADD .x0 .x22 .x25 .LSL 5,
   .logicalShift .W64 .ORR .x1 .xzr .x21 .LSL 0,
   .addSubShift .W64 .ADD .x2 .x9 .x25 .LSL 5]

theorem denArgs_bytes : denArgs = denArgsOps := by decide +kernel

theorem denCall_bytes : denCall = [callAt 128 arm64SubDelta] := by decide +kernel

def nextOps : List Instr :=
  [.addSubImm .W64 .ADD .x25 .x25 1#12 false,
   .addSubImm .W64 .SUBS .xzr .x25 1#12 true,
   .bCond .CC (-48#64)]

theorem next_bytes : next = nextOps := by decide +kernel

def batchArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x2 .x22 96#12 true,
   .addSubImm .W64 .ADD .x0 .x22 64#12 true,
   .adr false .x1 9240#64]

theorem batchArgs_bytes : batchArgs = batchArgsOps := by decide +kernel

theorem batchCall_bytes : batchCall = [callAt 156 arm64BatchDelta] := by decide +kernel

def rewindOps : List Instr :=
  [.moveWide .W64 .MOVZ .x25 0#16 0]

theorem rewind_bytes : rewind = rewindOps := by decide +kernel

def probeOps : List Instr :=
  [.addSubImm .W64 .ADD .x9 .x22 64#12 true,
   .addSubShift .W64 .ADD .x26 .x9 .x25 .LSL 5,
   .addSubImm .W64 .ADD .x9 .x22 128#12 true,
   .addSubShift .W64 .ADD .x27 .x9 .x25 .LSL 5,
   .addSubImm .W64 .ADD .x12 .x26 0#12 false,
   .moveWide .W64 .MOVZ .x9 0#16 0,
   .ldp .W64 false .x10 .x11 (.PostIndex .x12 16#64),
   .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0,
   .logicalShift .W64 .ORR .x9 .x9 .x11 .LSL 0,
   .ldp .W64 false .x10 .x11 (.PostIndex .x12 16#64),
   .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0,
   .logicalShift .W64 .ORR .x9 .x9 .x11 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x9 0#12 false,
   .bCond .NE 40#64]

theorem probe_bytes : probe = probeOps := by decide +kernel

def hitArgsOps : List Instr :=
  [.logicalShift .W64 .ORR .x4 .xzr .x27 .LSL 0,
   .addSubShift .W64 .ADD .x0 .x22 .x25 .LSL 5,
   .logicalShift .W64 .ORR .x1 .xzr .x20 .LSL 0,
   .logicalShift .W64 .ORR .x2 .xzr .x24 .LSL 0,
   .addSubImm .W64 .ADD .x3 .x22 160#12 true,
   .moveWide .W64 .MOVZ .x9 6#16 16,
   .str .X64 .x9 (.Offset .x3 0#64)]

theorem hitArgs_bytes : hitArgs = hitArgsOps := by decide +kernel

theorem hitCall_bytes : hitCall = [callAt 248 arm64QuotientDelta] := by decide +kernel

def skipOps : List Instr :=
  [.b 28#64]

theorem skip_bytes : skip = skipOps := by decide +kernel

def scaleArgsOps : List Instr :=
  [.logicalShift .W64 .ORR .x2 .xzr .x27 .LSL 0,
   .addSubImm .W64 .ADD .x9 .x22 32#12 true,
   .addSubShift .W64 .ADD .x0 .x9 .x25 .LSL 5,
   .addSubImm .W64 .ADD .x9 .x22 96#12 true,
   .addSubShift .W64 .ADD .x1 .x9 .x25 .LSL 5]

theorem scaleArgs_bytes : scaleArgs = scaleArgsOps := by decide +kernel

theorem scaleCall_bytes : scaleCall = [callAt 276 arm64MulDelta] := by decide +kernel

def advanceOps : List Instr :=
  [.addSubImm .W64 .ADD .x25 .x25 1#12 false,
   .addSubImm .W64 .SUBS .xzr .x25 1#12 true,
   .bCond .CC (-124#64)]

theorem advance_bytes : advance = advanceOps := by decide +kernel

def linearArgsOps : List Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x23 .LSL 0,
   .addSubImm .W64 .ADD .x1 .x19 0#12 false,
   .addSubImm .W64 .ADD .x2 .x22 128#12 true,
   .moveWide .W64 .MOVZ .x3 4096#16 0,
   .addSubImm .W64 .ADD .x4 .x22 160#12 true,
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

theorem linearCall_bytes : linearCall = [callAt 352 arm64LincombDelta] := by decide +kernel

def leaveOps : List Instr :=
  [.ldp .W64 false .x27 .x28 (.Offset .sp 80#64),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64#64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48#64),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .fp .lr (.PostIndex .sp 96#64),
   .ret .x30]

theorem leave_bytes : leave = leaveOps := by decide +kernel

end Crypto.Kzg.ProofImpl.ARM64
