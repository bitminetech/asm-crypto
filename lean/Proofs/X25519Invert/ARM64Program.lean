import Models.X25519InvertImage
import Proofs.X25519Mul.ARM64Equal
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.X25519.Invert.ARM64

open Crypto.Poly1305.ARM64 (callerEnter callerLeave)
open Crypto.X25519.Mul.ARM64 (mov movz)

def entry : List Arm64.Instr := callerEnter 64 ++
  [mov .x19 .x0,
   .ldp .W64 false .x9 .x10 (.Offset .x1 0),
   .ldp .W64 false .x11 .x12 (.Offset .x1 16),
   .stp .W64 .x9 .x10 (.Offset .sp 0),
   .stp .W64 .x11 .x12 (.Offset .sp 16),
   movz .x9 1,
   .stp .W64 .x9 .xzr (.Offset .sp 32),
   .stp .W64 .xzr .xzr (.Offset .sp 48),
   movz .x20 254]

def prepareOperands (right : BitVec 12) : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 32 false,
   .addSubImm .W64 .ADD .x1 .sp 32 false,
   .addSubImm .W64 .ADD .x2 .sp right false]

def callSquare : Arm64.Instr := .bl 0x60

def exponentTest : List Arm64.Instr :=
  [.adr false .x9 0x454,
   .bitfield .W64 .UBFM .x10 .x20 6 63,
   .ldr .W64 .X64 false .x9 (.RegOffset .x9 .x10 .UXTX 3),
   .dataProc2 .W64 .LSRV .x9 .x9 .x20,
   .tbz .W32 false .x9 0 20]

def callMultiply : Arm64.Instr := .bl 0x3c

def advanceRound : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .x20 .x20 1 false, .bCond .GE (-56#64)]

def finish : List Arm64.Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .sp 32),
   .ldp .W64 false .x11 .x12 (.Offset .sp 48),
   .stp .W64 .x9 .x10 (.Offset .x19 0),
   .stp .W64 .x11 .x12 (.Offset .x19 16)] ++ callerLeave 64

def program : List Arm64.Instr :=
  entry ++ prepareOperands 32 ++ [callSquare] ++ exponentTest ++
    prepareOperands 0 ++ [callMultiply] ++ advanceRound ++ finish

set_option maxRecDepth 8192 in
theorem exact_program : instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

theorem square_target : 0x50 + 0x60 = multiplyOffset := rfl

theorem multiply_target : 0x74 + 0x3c = multiplyOffset := rfl

theorem table_target : 0x54 + 0x454 = exponentOffset := rfl

end Crypto.X25519.Invert.ARM64
