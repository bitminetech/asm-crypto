import Proofs.BlsG1Add.ARMCode

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Add.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Crypto.ARM64.Imported

def compare (r : Arm64.Reg) : Arm64.Instr := .addSubImm .W64 .SUBS .xzr r 0#12 false

def loadPair (a b source : Arm64.Reg) : Arm64.Instr :=
  .ldp .W64 false a b (.PostIndex source 16#64)

def choosePair (a b x y : Arm64.Reg) : List Arm64.Instr :=
  [.condSelect .W64 .CSEL a x a .NE, .condSelect .W64 .CSEL b y b .NE]

def selectionPair : List Arm64.Instr :=
  [loadPair .x13 .x14 .x9, loadPair .x15 .x16 .x10, loadPair .x8 .x17 .x11, compare .x4] ++
  choosePair .x8 .x17 .x15 .x16 ++ [compare .x5] ++
  choosePair .x13 .x14 .x8 .x17 ++ [loadPair .x15 .x16 .x0, compare .x6] ++
  choosePair .x13 .x14 .x15 .x16 ++ [loadPair .x15 .x16 .x1, compare .x7] ++
  choosePair .x13 .x14 .x15 .x16 ++ [.stp .W64 .x13 .x14 (.PostIndex .x2 16#64)]

def decrement : Arm64.Instr := .addSubImm .W64 .SUB .x12 .x12 1#12 false

def repeatSelection : Arm64.Instr := .cbz .W64 true .x12 (-76#64)

def selectionIteration : List Arm64.Instr := selectionPair ++ [decrement, repeatSelection]

def selectorEntryCode : List Arm64.Instr :=
  [Crypto.BlsFp12Conjugate.ARM64.move .x3 .x2, Crypto.Poly1305.ARM64.addImm .x2 .x2 576#12]

def selectorReturnCode : List Arm64.Instr := [.moveWide .W64 .MOVZ .x0 0#16 0,.ret .lr]

def selectPrefix : List Arm64.Instr :=
  ((arm64SelectInstructions.take 96).mapM Crypto.Keccak256.ARM64.decodeChunk).getD []

theorem selector_code :
    selectPrefix.length = 96 ∧ checkStraightLine selectProgram 0 selectPrefix = true ∧
      checkStraightLine selectProgram 384 selectionIteration = true ∧
      checkStraightLine selectProgram 464 selectorReturnCode = true := by
  decide +kernel

end Crypto.BlsG1Add.ARM64
