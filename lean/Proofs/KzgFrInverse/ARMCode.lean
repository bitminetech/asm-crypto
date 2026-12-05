import Models.KzgFrInverseImage
import Proofs.KzgFrMul.ARMEqual

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov movz)

def inverseEnter : List Instr := saveCode 96 ++
  [.adr false .x2 (BitVec.ofNat 64 (arm64ExponentOffset - 0x1c))]

def enterPower : Instr := .bl (BitVec.ofInt 64 (arm64PowerDelta - 0x20))

def inverseProgram : List Instr := inverseEnter ++ [enterPower] ++ restoreCode 96

def copyPair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16)]

def copyInput : List Instr :=
  [.addSubImm .W64 .ADD .x11 .x1 0 false, .addSubImm .W64 .ADD .x12 .sp 32 false] ++ copyPair ++ copyPair

def setOne : List Instr :=
  [.adr false .x11 (BitVec.ofNat 64 (arm64OneOffset - 40 - 0x40)),
   .addSubImm .W64 .ADD .x11 .x11 40 false,
   .addSubImm .W64 .ADD .x12 .sp 0 false,
   .ldp .W64 false .x9 .x10 (.Offset .x11 0),
   .stp .W64 .x9 .x10 (.Offset .x12 0),
   .ldp .W64 false .x9 .x10 (.Offset .x11 16),
   .stp .W64 .x9 .x10 (.Offset .x12 16)]

def powerEnter : List Instr := saveCode 96 ++
  [.addSubImm .W64 .SUB .sp .sp 64 false, mov .x19 .x0, mov .x20 .x2] ++
  copyInput ++ setOne ++ [movz .x21 255]

def examineBit : List Instr :=
  [.bitfield .W64 .UBFM .x9 .x21 6 63,
   .ldr .W64 .X64 false .x10 (.RegOffset .x20 .x9 .UXTX 3),
   .dataProc2 .W64 .LSRV .x10 .x10 .x21]

def scanBranch : Instr := .tbz .W32 true .x10 0 16

def roundBranch : Instr := .tbz .W32 false .x10 0 20

def decrement : Instr := .addSubImm .W64 .SUBS .x21 .x21 1 false

def scanLatch : List Instr := [decrement, .bCond .GE (-20#64)]

def roundLatch : List Instr := [decrement, .bCond .GE (-52#64)]

def prepareOperands (right : BitVec 12) : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0 false, .addSubImm .W64 .ADD .x1 .sp 0 false,
   .addSubImm .W64 .ADD .x2 .sp right false]

def square : Instr := .bl (BitVec.ofInt 64 (arm64MultiplyDelta - 0x88))
def multiply : Instr := .bl (BitVec.ofInt 64 (arm64MultiplyDelta - 0xa8))

def copyResult : List Instr :=
  [.addSubImm .W64 .ADD .x11 .sp 0 false, .addSubImm .W64 .ADD .x12 .x19 0 false] ++ copyPair ++ copyPair

def powerReturn : List Instr := copyResult ++
  [.addSubImm .W64 .ADD .sp .sp 64 false] ++ restoreCode 96

def powerProgram : List Instr := powerEnter ++ examineBit ++ [scanBranch] ++ scanLatch ++ [.b 60] ++
  prepareOperands 0 ++ [square] ++ examineBit ++ [roundBranch] ++ prepareOperands 32 ++
    [multiply] ++ roundLatch ++ powerReturn

theorem inverse_exact :
    arm64InverseInstructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some inverseProgram := by
  decide +kernel

theorem power_exact :
    arm64PowerInstructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some powerProgram := by
  decide +kernel

end Crypto.Kzg.FrInverse.ARM64
