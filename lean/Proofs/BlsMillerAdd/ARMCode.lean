import Proofs.BlsMillerAdd.ARMPrepare

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 9600000
namespace Crypto.BlsMillerAdd.ARM64

open Crypto.BlsMillerAdd.Image
open Crypto.Poly1305.ARM64 (addImm callerLeave checkStraightLine decodeAt)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Arm64 (Instr)

def operations : List Instr := lineSites.flatMap fun (s, site) => arguments s ++ [call s site]

def copyPair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64)]

def copyCycle : List Instr := copyPair ++
  [.addSubImm .W64 .SUBS .x13 .x13 1 false, .bCond .NE (-12#64)]

def copyQ : List Instr := [move .x11 .x21, move .x12 .x23, .moveWide .W64 .MOVZ .x13 12 0]

def fillZ : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta - 56 - 280)), addImm .x11 .x11 56,
    addImm .x12 .x23 192] ++ (List.replicate 3 copyPair).flatten ++
  [addImm .x12 .x23 240] ++ List.replicate 3 (.stp .W64 .xzr .xzr (.PostIndex .x12 16))

def copyT : List Instr := [move .x11 .x20, addImm .x12 .x23 288, .moveWide .W64 .MOVZ .x13 18 0]

def sumArgs : List Instr := [addImm .x0 .x23 288, addImm .x1 .x23 0, addImm .x2 .x20 0]
def sumCall : Instr := .bl (BitVec.ofInt 64 (arm64G2AddDelta - 372))
def release : List Instr := .moveWide .W64 .MOVZ .x0 0 0 :: callerLeave 672

def code := capture ++ operations ++ copyQ ++ copyCycle ++ fillZ ++ copyT ++ copyCycle ++
  sumArgs ++ [sumCall] ++ release

theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

theorem exact_fragments :
    checkStraightLine program 252 copyQ = true ∧
    checkStraightLine program 264 copyCycle = true ∧
    checkStraightLine program 280 fillZ = true ∧
    checkStraightLine program 332 copyT = true ∧
    checkStraightLine program 344 copyCycle = true ∧
    checkStraightLine program 360 sumArgs = true ∧
    decodeAt program 372 = some sumCall ∧
    checkStraightLine program 376 release = true := by decide +kernel

#print axioms exact_code
#print axioms exact_fragments

end Crypto.BlsMillerAdd.ARM64
