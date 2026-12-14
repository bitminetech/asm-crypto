import Models.BlsFp12FrobeniusImage
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.BlsFp6Mul.ARMLeafMul
import Proofs.BlsFpNeg.ARM64StandardEqual
import Proofs.BlsFp2MulStandard.ARMInvocation

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)
open Crypto.ARM64.Imported

def capture : List Arm64.Instr :=
  callerEnter 96 ++ [move .x19 .x1, move .x20 .x0,
    .adr false .x21 (BitVec.ofInt 64 (arm64PowersDelta - 40)), .moveWide .W64 .MOVZ .x22 0 0]

def addresses : List Arm64.Instr :=
  [.adr false .x9 (BitVec.ofInt 64 (arm64PositionsDelta - 48)),
   .addSubShift .W64 .ADD .x9 .x9 .x22 .LSL 2,
   .ldr .W32 .H16 false .x23 (.Offset .x9 0),
   .ldr .W32 .H16 false .x24 (.Offset .x9 2),
   .addSubShift .W64 .ADD .x10 .x20 .x23 .LSL 0, addImm .x11 .sp 0]

def loadPair (dstHi : Nat) : List Arm64.Instr :=
  [.ldp .W64 false .x12 .x13 (.Offset .x10 (BitVec.ofNat 64 dstHi)),
   .stp .W64 .x12 .x13 (.Offset .x11 (BitVec.ofNat 64 dstHi))]

def copy : List Arm64.Instr := loadPair 0 ++ loadPair 16 ++ loadPair 32

def readyNegate : List Arm64.Instr := [addImm .x0 .x10 48, addImm .x1 .sp 48]

def callNegate : Arm64.Instr := .bl (BitVec.ofInt 64 (arm64NegateDelta - arm64NegateOffset))

def readyMultiply : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x9 96 0, .dataProc3 .W64 .MADD .x1 .x24 .x9 .x21,
   .addSubShift .W64 .ADD .x2 .x19 .x23 .LSL 0, addImm .x0 .sp 0]

def callMultiply : Arm64.Instr := .bl (BitVec.ofInt 64 (arm64MultiplyDelta - arm64MultiplyOffset))

def count : List Arm64.Instr :=
  [addImm .x22 .x22 1, .addSubImm .W64 .SUBS .xzr .x22 6 false, .bCond .CC (-88#64)]

def code : List Arm64.Instr :=
  capture ++ addresses ++ copy ++ readyNegate ++ [callNegate] ++ readyMultiply ++ [callMultiply] ++
    count ++ callerLeave 96

set_option maxRecDepth 13000 in
theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsFp12Frobenius.ARM64
