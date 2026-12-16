import Proofs.KzgQuotientInDomain.ARMFragments

namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Kzg.QuotientInDomain.Image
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
   .logicalShift .W64 .ORR .x19 .xzr .x4 .LSL 0,
   .logicalShift .W64 .ORR .x20 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x21 .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR .x22 .xzr .x2 .LSL 0,
   .logicalShift .W64 .ORR .x23 .xzr .x3 .LSL 0,
   .addSubImm .W64 .ADD .x24 .x23 32#12 true,
   .addSubImm .W64 .ADD .x25 .x23 64#12 true,
   .logicalShift .W64 .ORR .x0 .xzr .x23 .LSL 0]

theorem setup_bytes : setup = setupOps := by decide +kernel

theorem domainCall_bytes : domainCall = [callAt 64 arm64DomainDelta] := by decide +kernel

def startOps : List Instr :=
  [.moveWide .W64 .MOVZ .x26 0#16 0]

theorem start_bytes : start = startOps := by decide +kernel

def subArgsOps : List Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0,
   .addSubShift .W64 .ADD .x1 .x23 .x26 .LSL 5,
   .addSubImm .W64 .ADD .x2 .sp 0#12 false]

theorem subArgs_bytes : subArgs = subArgsOps := by decide +kernel

theorem subCall_bytes : subCall = [callAt 84 arm64SubDelta] := by decide +kernel

def mulArgsOps : List Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 0#12 false,
   .addSubShift .W64 .ADD .x2 .x24 .x26 .LSL 5]

theorem mulArgs_bytes : mulArgs = mulArgsOps := by decide +kernel

theorem mulCall_bytes : mulCall = [callAt 100 arm64MulDelta] := by decide +kernel

def nextOps : List Instr :=
  [.addSubImm .W64 .ADD .x26 .x26 1#12 false,
   .addSubImm .W64 .SUBS .xzr .x26 1#12 true,
   .bCond .CC (-40#64)]

theorem next_bytes : next = nextOps := by decide +kernel

def batchArgsOps : List Instr :=
  [.logicalShift .W64 .ORR .x2 .xzr .x25 .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr .x24 .LSL 0,
   .adr false .x1 9588#64]

theorem batchArgs_bytes : batchArgs = batchArgsOps := by decide +kernel

theorem batchCall_bytes : batchCall = [callAt 128 arm64BatchDelta] := by decide +kernel

def clearOps : List Instr :=
  [.addSubImm .W64 .ADD .x12 .x19 0#12 false,
   .stp .W64 .xzr .xzr (.PostIndex .x12 16#64),
   .stp .W64 .xzr .xzr (.PostIndex .x12 16#64),
   .moveWide .W64 .MOVZ .x26 0#16 0]

theorem clear_bytes : clear = clearOps := by decide +kernel

def diffArgsOps : List Instr :=
  [.addSubShift .W64 .ADD .x27 .x23 .x26 .LSL 5,
   .addSubShift .W64 .ADD .x0 .x21 .x26 .LSL 5,
   .logicalShift .W64 .ORR .x1 .xzr .x22 .LSL 0,
   .addSubImm .W64 .ADD .x2 .sp 0#12 false]

theorem diffArgs_bytes : diffArgs = diffArgsOps := by decide +kernel

theorem diffCall_bytes : diffCall = [callAt 164 arm64SubDelta] := by decide +kernel

def scaleArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0#12 false,
   .addSubImm .W64 .ADD .x1 .x27 0#12 false,
   .addSubImm .W64 .ADD .x2 .sp 32#12 false]

theorem scaleArgs_bytes : scaleArgs = scaleArgsOps := by decide +kernel

theorem scaleCall_bytes : scaleCall = [callAt 180 arm64MulDelta] := by decide +kernel

def weightArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 32#12 false,
   .addSubShift .W64 .ADD .x1 .x25 .x26 .LSL 5,
   .addSubImm .W64 .ADD .x2 .sp 0#12 false]

theorem weightArgs_bytes : weightArgs = weightArgsOps := by decide +kernel

theorem weightCall_bytes : weightCall = [callAt 196 arm64MulDelta] := by decide +kernel

def addArgsOps : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x19 0#12 false,
   .addSubImm .W64 .ADD .x1 .sp 0#12 false,
   .addSubImm .W64 .ADD .x2 .sp 32#12 false]

theorem addArgs_bytes : addArgs = addArgsOps := by decide +kernel

theorem addCall_bytes : addCall = [callAt 212 arm64AddDelta] := by decide +kernel

def copyOps : List Instr :=
  [.addSubImm .W64 .ADD .x11 .sp 32#12 false,
   .addSubImm .W64 .ADD .x12 .x19 0#12 false,
   .ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64),
   .ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64)]

theorem copy_bytes : copy = copyOps := by decide +kernel

def advanceOps : List Instr :=
  [.addSubImm .W64 .ADD .x26 .x26 1#12 false,
   .addSubImm .W64 .SUBS .xzr .x26 1#12 true,
   .bCond .CC (-100#64)]

theorem advance_bytes : advance = advanceOps := by decide +kernel

def finishOps : List Instr :=
  [.moveWide .W64 .MOVZ .x0 0#16 0,
   .addSubImm .W64 .ADD .sp .sp 64#12 false,
   .ldp .W64 false .x27 .x28 (.Offset .sp 80#64),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64#64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48#64),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .fp .lr (.PostIndex .sp 96#64),
   .ret .x30]

theorem finish_bytes : finish = finishOps := by decide +kernel

end Crypto.Kzg.QuotientInDomain.ARM64
