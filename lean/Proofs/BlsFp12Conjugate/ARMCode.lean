import Models.BlsFp12ConjugateImage
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.Keccak256.ARM64Code
import Proofs.HMACSHA256.ARM64Return

namespace Crypto.BlsFp12Conjugate.ARM64

open Crypto.Poly1305.ARM64 (addImm)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def move (dst src : Arm64.Reg) : Arm64.Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def prepare : List Arm64.Instr :=
  saveCode 96#64 ++ [move .x19 .x0, move .x20 .x1, addImm .x11 .x20 0, addImm .x12 .x19 0]

def copyPair : List Arm64.Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16), .stp .W64 .x9 .x10 (.PostIndex .x12 16)]

def copy : List Arm64.Instr := (List.replicate 18 copyPair).flatten

def highArgs : List Arm64.Instr := [addImm .x0 .x19 288, addImm .x1 .x20 288]
def call : Arm64.Instr := .bl (BitVec.ofInt 64 (arm64ReferenceDelta - 196))
def code : List Arm64.Instr := prepare ++ copy ++ highArgs ++ [call] ++ restoreCode 96#64

set_option maxRecDepth 10000 in
theorem exact_code :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp12Conjugate.ARM64
