import Models.Ed25519PointEncodeImage
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.Poly1305.ARM64Replay

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine decodeAt callerEnter callerLeave)

def image := routineImage instructions

def prologue := callerEnter 96#12
def epilogue := callerLeave 96#12

def fromSP (r : Reg) (off : BitVec 12) := Instr.addSubImm .W64 .ADD r .sp off false
def fromPoint (off : BitVec 12) := Instr.addSubImm .W64 .ADD .x0 .x20 off false
def move (dst src : Reg) := Instr.logicalShift .W64 .ORR dst .xzr src .LSL 0

def powerArgs : List Instr :=
  [move .x19 .x1, move .x20 .x0, fromPoint 64, .adr false .x1 2028#64, fromSP .x2 0]

def mulXArgs : List Instr := [fromSP .x2 32, move .x0 .x20, fromSP .x1 0]
def mulYArgs : List Instr := [fromSP .x2 64, fromPoint 32, fromSP .x1 0]
def freezeXArgs : List Instr := [fromSP .x0 32, fromSP .x1 0]
def freezeYArgs : List Instr := [fromSP .x0 64, fromSP .x1 32]

def storeResult : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .sp 0),
    .ldp .W64 false .x10 .x11 (.Offset .sp 32#64), .ldp .W64 false .x12 .x13 (.Offset .sp 48#64),
    .logicalShift .W64 .ORR .x13 .x13 .x9 .LSL 63,
    .stp .W64 .x10 .x11 (.Offset .x19 0), .stp .W64 .x12 .x13 (.Offset .x19 16#64)]

theorem decodes :
    checkStraightLine image 0 prologue = true ∧
    checkStraightLine image 32 powerArgs = true ∧
    decodeAt image 52 = some (.bl (BitVec.ofNat 64 powerOffset - 52#64)) ∧
    checkStraightLine image 56 mulXArgs = true ∧
    decodeAt image 68 = some (.bl (BitVec.ofNat 64 multiplyOffset - 68#64)) ∧
    checkStraightLine image 72 mulYArgs = true ∧
    decodeAt image 84 = some (.bl (BitVec.ofNat 64 multiplyOffset - 84#64)) ∧
    checkStraightLine image 88 freezeXArgs = true ∧
    decodeAt image 96 = some (.bl (BitVec.ofNat 64 freezeOffset - 96#64)) ∧
    checkStraightLine image 100 freezeYArgs = true ∧
    decodeAt image 108 = some (.bl (BitVec.ofNat 64 freezeOffset - 108#64)) ∧
    checkStraightLine image 112 storeResult = true ∧
    checkStraightLine image 136 epilogue = true := by decide +kernel

end Crypto.Ed25519.PointEncode.ARM64
