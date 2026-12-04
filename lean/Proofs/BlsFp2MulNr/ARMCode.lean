import Models.BlsFp2MulNrImage
import Proofs.BlsFp12Conjugate.ARMCode

namespace Crypto.BlsFp2MulNr.ARM64

open Crypto.BlsFp12Conjugate.ARM64 (move copyPair)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)

def beforeSub : List Arm64.Instr :=
  callerEnter 48 ++ [move .x19 .x0, move .x20 .x1, addImm .x0 .sp 0, addImm .x1 .x20 0, addImm .x2 .x20 48]

def subtractCall : Arm64.Instr := .bl (BitVec.ofInt 64 (arm64SubDelta - arm64SubCallOffset))

def beforeAdd : List Arm64.Instr := [addImm .x0 .x19 48, addImm .x1 .x20 0, addImm .x2 .x20 48]

def additionCall : Arm64.Instr := .bl (BitVec.ofInt 64 (arm64AddDelta - arm64AddCallOffset))

def copyStart : List Arm64.Instr := [addImm .x11 .sp 0, addImm .x12 .x19 0]
def copy : List Arm64.Instr := (List.replicate 3 copyPair).flatten

def code : List Arm64.Instr :=
  beforeSub ++ [subtractCall] ++ beforeAdd ++ [additionCall] ++ copyStart ++ copy ++ callerLeave 48

theorem exact_code :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp2MulNr.ARM64
