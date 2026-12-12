import Models.KzgBitReversalImage
import Proofs.Keccak256.ARM64Code

namespace Crypto.KzgBitReversal.ARM64

open Arm64 (Instr)

def zeroSize : Instr := .cbz .W64 false .x2 88

def setup : List Instr :=
  [.dataProc1 .W64 .CLZ .x9 .x1, .addSubImm .W64 .ADD .x9 .x9 1 false,
   .moveWide .W64 .MOVZ .x10 0 0]

def indexPair : List Instr :=
  [.dataProc1 .W64 .RBIT .x11 .x10, .dataProc2 .W64 .LSRV .x11 .x11 .x9,
   .addSubShift .W64 .SUBS .xzr .x10 .x11 .LSL 0, .bCond .CS 48]

def addresses : List Instr :=
  [.dataProc3 .W64 .MADD .x12 .x10 .x2 .xzr,
   .addSubShift .W64 .ADD .x12 .x0 .x12 .LSL 0,
   .dataProc3 .W64 .MADD .x13 .x11 .x2 .xzr,
   .addSubShift .W64 .ADD .x13 .x0 .x13 .LSL 0,
   .logicalShift .W64 .ORR .x14 .xzr .x2 .LSL 0]

def exchange : List Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x12 0),
   .ldp .W64 false .x5 .x6 (.Offset .x13 0),
   .stp .W64 .x5 .x6 (.PostIndex .x12 16),
   .stp .W64 .x3 .x4 (.PostIndex .x13 16),
   .addSubImm .W64 .SUBS .x14 .x14 16 false,
   .bCond .NE (-20#64)]

def advance : List Instr :=
  [.addSubImm .W64 .ADD .x10 .x10 1 false,
   .addSubShift .W64 .SUBS .xzr .x10 .x1 .LSL 0, .bCond .CC (-68#64)]

def prepareInputs : List Instr :=
  [.ldr .W64 .X64 false .x1 (.Offset .x1 0), .ldr .W64 .X64 false .x2 (.Offset .x2 0)]

def clearStatus : Instr := .moveWide .W64 .MOVZ .x0 0 0

def finish : List Instr := [clearStatus, .ret .lr]

def program : List Instr :=
  prepareInputs ++ [zeroSize] ++ setup ++ indexPair ++ addresses ++ exchange ++ advance ++ finish

set_option maxRecDepth 8192 in
theorem exact_program : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

end Crypto.KzgBitReversal.ARM64
