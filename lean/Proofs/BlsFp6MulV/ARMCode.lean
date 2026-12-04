import Models.BlsFp6MulVImage
import Proofs.BlsFp12Conjugate.ARMCode

namespace Crypto.BlsFp6MulV.ARM64

open Crypto.BlsFp12Conjugate.ARM64 (move copyPair)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)

def prepare : List Arm64.Instr :=
  callerEnter 96 ++ [move .x19 .x0, move .x20 .x1, addImm .x0 .sp 0, addImm .x1 .x20 192]

def call : Arm64.Instr := .bl (BitVec.ofInt 64 (arm64CalleeDelta - arm64CallOffset))

def highArgs : List Arm64.Instr := [addImm .x11 .x20 96, addImm .x12 .x19 192]
def middleArgs : List Arm64.Instr := [addImm .x11 .x20 0, addImm .x12 .x19 96]
def lowArgs : List Arm64.Instr := [addImm .x11 .sp 0, addImm .x12 .x19 0]
def copy : List Arm64.Instr := (List.replicate 6 copyPair).flatten

def code : List Arm64.Instr :=
  prepare ++ [call] ++ highArgs ++ copy ++ middleArgs ++ copy ++ lowArgs ++ copy ++ callerLeave 96

set_option maxRecDepth 10000 in
theorem exact_code :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp6MulV.ARM64
