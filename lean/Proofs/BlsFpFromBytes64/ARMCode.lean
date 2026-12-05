import Models.BlsFpFromBytes64Image
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64 (Instr)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)

def capture : List Instr := callerEnter 144 ++ [move .x19 .x0, move .x20 .x1]

def loadPair (source destination : Nat) : List Instr :=
  [.ldp .W64 false .x10 .x9 (.Offset .x20 (BitVec.ofNat 64 source)),
   .dataProc1 .W64 .REV .x9 .x9, .dataProc1 .W64 .REV .x10 .x10,
   .stp .W64 .x9 .x10 (.Offset .sp (BitVec.ofNat 64 destination))]

def clearUpper : List Instr :=
  [addImm .x12 .sp 64,
   .stp .W64 .xzr .xzr (.PostIndex .x12 16),
   .stp .W64 .xzr .xzr (.PostIndex .x12 16)]

def loadInput : List Instr :=
  loadPair 48 0 ++ loadPair 32 16 ++ loadPair 16 32 ++ loadPair 0 48 ++ clearUpper

def lowArguments : List Instr :=
  [.adr false .x2 (35860#64),
   addImm .x2 .x2 104, addImm .x0 .sp 96, addImm .x1 .sp 0]

def highArguments : List Instr :=
  [.adr false .x2 (38520#64),
   addImm .x0 .sp 0, addImm .x1 .sp 48]

def addArguments : List Instr :=
  [addImm .x0 .x19 0, addImm .x1 .sp 96, addImm .x2 .sp 0]

def lowCall : Instr := .bl (BitVec.ofInt 64 (arm64MulDelta - 132))
def highCall : Instr := .bl (BitVec.ofInt 64 (arm64MulDelta - 148))
def sumCall : Instr := .bl (BitVec.ofInt 64 (arm64AddDelta - 164))

def leave : List Instr := callerLeave 144

def code : List Instr :=
  capture ++ loadInput ++ lowArguments ++ [lowCall] ++ highArguments ++ [highCall] ++
    addArguments ++ [sumCall] ++ leave

theorem exact_code :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFpFromBytes64.ARM64
