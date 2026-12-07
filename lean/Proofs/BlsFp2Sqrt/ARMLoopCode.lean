import Proofs.BlsFp2Sqrt.ARMControl

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def decrement : Instr := .addSubImm .W64 .SUB .x16 .x16 1 false
def repeatLoop (disp : BitVec 64) : Instr := .cbz .W64 true .x16 disp
def initializeCounter : Instr := .moveWide .W64 .MOVZ .x16 6 0

def loadAdvance (dst ptr : Reg) : Instr := .ldr .W64 .X64 false dst (.PostIndex ptr 8)
def loadAt (dst ptr : Reg) (offset : BitVec 64) : Instr := .ldr .W64 .X64 false dst (.Offset ptr offset)
def accumulate : Instr := .logicalShift .W64 .ORR .x15 .x15 .x9 .LSL 0
def setZero (dst : Reg) : Instr := .moveWide .W64 .MOVZ dst 0 0
def compareZero (src : Reg) : Instr := .addSubImm .W64 .SUBS .xzr src 0 false
def setIfEqual (dst : Reg) : Instr := .condSelect .W64 .CSINC dst .xzr .xzr .NE
def checkPair : List Instr :=
  [loadAdvance .x9 .x13, loadAdvance .x10 .x14,
   .logicalShift .W64 .EOR .x9 .x9 .x10 .LSL 0, accumulate,
   decrement, repeatLoop (-20)]

def checkZero : List Instr :=
  [loadAdvance .x9 .x13, accumulate, decrement, repeatLoop (-12)]

def selectDelta : List Instr :=
  [loadAdvance .x9 .x13, loadAt .x10 .x14 0,
   .condSelect .W64 .CSEL .x9 .x9 .x10 .EQ, .str .X64 .x9 (.PostIndex .x14 8),
   decrement, repeatLoop (-20)]

def selectResult : List Instr :=
  [loadAt .x9 .x13 0, loadAt .x10 .x13 48,
   .condSelect .W64 .CSEL .x11 .x9 .x10 .NE, .condSelect .W64 .CSEL .x12 .x10 .x9 .NE,
   .str .X64 .x11 (.Offset .x14 0), .str .X64 .x12 (.Offset .x14 48),
   addImm .x13 .x13 8, addImm .x14 .x14 8, decrement, repeatLoop (-36)]

def segment (start finish : Nat) : List Instr :=
  (wrapperCode.drop (start / 4)).take ((finish - start) / 4)

theorem norm_comparison_packet : segment 124 172 =
    [addImm .x13 .sp 96, addImm .x14 .sp 48, setZero .x15, initializeCounter] ++
    checkPair ++ [compareZero .x15, setIfEqual .x21] := by decide +kernel

theorem delta_selection_packet : segment 204 272 =
    [addImm .x13 .x20 48, setZero .x15, initializeCounter] ++ checkZero ++
    [compareZero .x15, move .x13 .x20, addImm .x14 .sp 48, initializeCounter] ++ selectDelta := by
  decide +kernel

theorem delta_comparison_packet : segment 304 352 =
    [addImm .x13 .sp 0, addImm .x14 .sp 48, setZero .x15, initializeCounter] ++
    checkPair ++ [compareZero .x15, setIfEqual .x22] := by decide +kernel

theorem result_selection_packet : segment 396 480 =
    [.cbz .W64 false .x21 68, compareZero .x22, addImm .x13 .sp 96,
      move .x14 .x19, initializeCounter] ++ selectResult ++
    [setZero .x0, .b 8, .moveWide .W64 .MOVZ .x0 10 0,
      .addSubImm .W64 .ADD .sp .sp 192 false,
      .ldp .W64 false .x27 .x28 (.Offset .sp 80),
      .ldp .W64 false .x25 .x26 (.Offset .sp 64)] := by decide +kernel

end Crypto.BlsFp2Sqrt.ARM64
