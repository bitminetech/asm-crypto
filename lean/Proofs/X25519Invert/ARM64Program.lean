import Models.X25519InvertImage
import Proofs.X25519MulStandard.ARM64Replay
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.X25519.Invert.ARM64

open Crypto.Poly1305.ARM64 (callerEnter callerLeave)
open Crypto.X25519.Mul.Standard.ARM64 (mov movz)

def entry : List Arm64.Instr := callerEnter 64 ++
  [mov .x19 .x1,
   mov .x21 .x0,
   movz .x9 1,
   .stp .W64 .x9 .xzr (.Offset .sp 32),
   .stp .W64 .xzr .xzr (.Offset .sp 48),
   movz .x20 254]

def squareOperands : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 32 false,
   .addSubImm .W64 .ADD .x1 .sp 32 false,
   .addSubImm .W64 .ADD .x2 .sp 0 false]

def multiplyOperands : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0 false,
   mov .x1 .x21,
   .addSubImm .W64 .ADD .x2 .sp 32 false]

def callSquare : Arm64.Instr := .bl 0x7c

def exponentTest : List Arm64.Instr :=
  [.adr false .x9 0x470,
   .bitfield .W64 .UBFM .x10 .x20 6 63,
   .ldr .W64 .X64 false .x9 (.RegOffset .x9 .x10 .UXTX 3),
   .dataProc2 .W64 .LSRV .x9 .x9 .x20,
   .tbz .W32 false .x9 0 24]

def callMultiply : Arm64.Instr := .bl 0x58

def retainSquare : List Arm64.Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .sp 0),
   .ldp .W64 false .x11 .x12 (.Offset .sp 16),
   .stp .W64 .x9 .x10 (.Offset .sp 32),
   .stp .W64 .x11 .x12 (.Offset .sp 48)]

def advanceRound : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .x20 .x20 1 false, .bCond .GE (-76#64)]

def finish : List Arm64.Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .sp 32),
   .ldp .W64 false .x11 .x12 (.Offset .sp 48),
   .stp .W64 .x9 .x10 (.Offset .x19 0),
   .stp .W64 .x11 .x12 (.Offset .x19 16)] ++ callerLeave 64

def program : List Arm64.Instr :=
  entry ++ squareOperands ++ [callSquare] ++ exponentTest ++
    multiplyOperands ++ [callMultiply, .b 20] ++ retainSquare ++ advanceRound ++ finish

set_option maxRecDepth 8192 in
theorem exact_program : instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

theorem square_target : 0x44 + 0x7c = multiplyOffset := rfl

theorem multiply_target : 0x68 + 0x58 = multiplyOffset := rfl

theorem table_target : 0x48 + 0x470 = exponentOffset := rfl

end Crypto.X25519.Invert.ARM64
