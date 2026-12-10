import Models.BlsFp2SignBitStandardImage
import Proofs.HMACSHA256.ARM64Frame
import Proofs.HMACSHA256.ARM64Return
import Proofs.Keccak256.ARM64Code

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def copy (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def beforeFirst : List Instr := saveCode 112#64 ++
  [copy .x19 .x1, copy .x20 .x0,
   .addSubImm .W64 .ADD .x0 .x20 0 false,
   .addSubImm .W64 .ADD .x1 .sp 96 false]

def firstCall : Instr := .bl (BitVec.ofInt 64 (arm64SignDelta - 44))

def beforeSecond : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x20 48 false, .addSubImm .W64 .ADD .x1 .sp 104 false]

def secondCall : Instr := .bl (BitVec.ofInt 64 (arm64SignDelta - 56))

def foldPair : List Instr :=
  [.ldp .W64 false .x10 .x11 (.PostIndex .x12 16),
   .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0,
   .logicalShift .W64 .ORR .x9 .x9 .x11 .LSL 0]

def selectSign : List Instr :=
  [.addSubImm .W64 .ADD .x12 .x20 48 false, .moveWide .W64 .MOVZ .x9 0 0] ++
  foldPair ++ foldPair ++ foldPair ++
  [.addSubImm .W64 .SUBS .xzr .x9 0 false,
   .ldr .W64 .X64 false .x10 (.Offset .sp 96),
   .ldr .W64 .X64 false .x11 (.Offset .sp 104),
   .condSelect .W64 .CSEL .x10 .x10 .x11 .EQ,
   .str .X64 .x10 (.Offset .x19 0)]

def returnCode : List Instr := [.moveWide .W64 .MOVZ .x0 0 0] ++ restoreCode 112#64

def program : List Instr :=
  beforeFirst ++ [firstCall] ++ beforeSecond ++ [secondCall] ++ selectSign ++ returnCode

theorem exact_program :
    (arm64Instructions.take 39).mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

end Crypto.BlsFp2SignBit.ARM64.StandardCall
