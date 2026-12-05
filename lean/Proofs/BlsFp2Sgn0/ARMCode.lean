import Models.BlsFp2Sgn0Image
import Proofs.HMACSHA256.ARM64Frame
import Proofs.Keccak256.ARM64Code

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def copy (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def arguments (input : BitVec 12) : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0 false, .addSubImm .W64 .ADD .x1 .x20 input false]

def beforeFirst : List Instr := saveCode 96#64 ++
  [.addSubImm .W64 .SUB .sp .sp 48 false, copy .x19 .x0, copy .x20 .x1] ++ arguments 0

def firstCall : Instr := .bl (BitVec.ofInt 64 (arm64CanonicalDelta - 48))
def secondCall : Instr := .bl (BitVec.ofInt 64 (arm64CanonicalDelta - 120))

def foldPair : List Instr :=
  [.ldp .W64 false .x10 .x11 (.PostIndex .x12 16),
   .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0, .logicalShift .W64 .ORR .x9 .x9 .x11 .LSL 0]

def beforeSecond : List Instr :=
  [.ldr .W64 .X64 false .x21 (.Offset .sp 0), .logicalImm .W64 .AND .x21 .x21 1,
   .addSubImm .W64 .ADD .x12 .sp 0 false, .moveWide .W64 .MOVZ .x9 0 0] ++
  foldPair ++ foldPair ++ foldPair ++
  [.addSubImm .W64 .SUBS .xzr .x9 0 false, .condSelect .W64 .CSINC .x22 .xzr .xzr .NE] ++ arguments 48

def emit : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .sp 0), .logicalShift .W64 .AND .x9 .x9 .x22 .LSL 0,
   .logicalShift .W64 .ORR .x9 .x9 .x21 .LSL 0, .str .X64 .x9 (.Offset .x19 0)]

def epilogue : List Instr := .addSubImm .W64 .ADD .sp .sp 48 false :: restoreCode 96#64

def program := beforeFirst ++ [firstCall] ++ beforeSecond ++ [secondCall] ++ emit ++ epilogue

theorem exact_program : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by decide +kernel

end Crypto.BlsFp2Sgn0.ARM64
