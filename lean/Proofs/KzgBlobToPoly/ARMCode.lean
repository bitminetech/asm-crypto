import Models.KzgBlobToPolyImage
import Proofs.ARM64.LinkedExecution
import Proofs.HMACSHA256.ARM64Return
import Proofs.Keccak256.ARM64Code

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def parserBase (base : Word) : Word := base + BitVec.ofInt 64 arm64ParserDelta

def move (destination source : Reg) : Instr :=
  .logicalShift .W64 .ORR destination .xzr source .LSL 0

def countLoad : Instr := .ldr .W64 .X64 false .x21 (.Offset .x1 0)

def enter : List Instr :=
  saveCode 96 ++ [move .x19 .x2, move .x20 .x0, countLoad, .moveWide .W64 .MOVZ .x22 0 0]

def testIndex : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x22 .x21 .LSL 0, .bCond .CS 28]

def operands : List Instr :=
  [.addSubShift .W64 .ADD .x0 .x20 .x22 .LSL 5,
   .addSubShift .W64 .ADD .x1 .x19 .x22 .LSL 5]

def call : Instr := .bl (BitVec.ofInt 64 (arm64ParserDelta - arm64ParserCall))

def testStatus : Instr := .cbz .W64 true .x0 16#64

def increment : List Instr := [.addSubImm .W64 .ADD .x22 .x22 1 false, .b (-28#64)]

def success : Instr := .moveWide .W64 .MOVZ .x0 0 0

def leave : List Instr := restoreCode 96

def code : List Instr :=
  enter ++ testIndex ++ operands ++ [call, testStatus] ++ increment ++ [success] ++ leave

def image := routineImage arm64Instructions

theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

theorem fragments_checked :
    checkStraightLine image 0 enter = true ∧
    checkStraightLine image 0x2c testIndex = true ∧
    checkStraightLine image 0x34 operands = true ∧
    decodeAt image arm64ParserCall = some call ∧
    checkStraightLine image 0x40 [testStatus] = true ∧
    checkStraightLine image 0x44 increment = true ∧
    checkStraightLine image 0x4c [success] = true ∧
    checkStraightLine image 0x50 leave = true := by
  decide +kernel

end Crypto.Kzg.BlobToPoly.ARM64
