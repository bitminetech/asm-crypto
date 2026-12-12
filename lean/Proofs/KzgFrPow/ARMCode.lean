import Models.KzgFrPowImage
import Proofs.KzgFrInverse.ARMCode

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 (Instr)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.Kzg.FrInverse.ARM64 (copyPair copyResult examineBit scanBranch scanLatch decrement)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def powerImage := routineImage arm64Instructions

def productBase (base : Word) : Word := base + BitVec.ofInt 64 arm64MultiplyDelta

inductive Image | power | product

def imageAt (base : Word) : Image → Arm64.Program
  | .power => powerImage base
  | .product => Crypto.Kzg.FrMul.ARM64.program (productBase base)

def copyInput : List Instr :=
  [.addSubImm .W64 .ADD .x11 .x0 0 false, .addSubImm .W64 .ADD .x12 .sp 32 false] ++ copyPair ++ copyPair

def setOne : List Instr :=
  [.adr false .x11 (BitVec.ofNat 64 (arm64OneOffset - 40 - 0x40)),
   .addSubImm .W64 .ADD .x11 .x11 40 false,
   .addSubImm .W64 .ADD .x12 .sp 0 false,
   .ldp .W64 false .x9 .x10 (.Offset .x11 0),
   .stp .W64 .x9 .x10 (.Offset .x12 0),
   .ldp .W64 false .x9 .x10 (.Offset .x11 16),
   .stp .W64 .x9 .x10 (.Offset .x12 16)]

def initializeCode : List Instr := saveCode 96 ++
  [.addSubImm .W64 .SUB .sp .sp 96 false, mov .x19 .x2, mov .x20 .x1] ++
  copyInput ++ setOne ++ [movz .x21 255]

inductive Product | square | multiply

def Product.prepareOffset : Product → Nat
  | .square => 0x7c
  | .multiply => 0x9c

def Product.leftOffset : Product → BitVec 12
  | .square => 0
  | .multiply => 64

def Product.rightOffset : Product → BitVec 12
  | .square => 0
  | .multiply => 32

def Product.outputOffset : Product → BitVec 12
  | .square => 64
  | .multiply => 0

def Product.prepare (p : Product) : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp p.leftOffset false,
   .addSubImm .W64 .ADD .x1 .sp p.rightOffset false,
   .addSubImm .W64 .ADD .x2 .sp p.outputOffset false]

def Product.call (p : Product) : Instr :=
  .bl (BitVec.ofInt 64 (arm64MultiplyDelta - (p.prepareOffset + 12 : Nat)))

def copySquare : List Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .sp 64),
   .ldp .W64 false .x11 .x12 (.Offset .sp 80),
   .stp .W64 .x9 .x10 (.Offset .sp 0),
   .stp .W64 .x11 .x12 (.Offset .sp 16)]

def finish : List Instr := copyResult ++ [movz .x0 0, .addSubImm .W64 .ADD .sp .sp 96 false] ++ restoreCode 96

def powerProgram : List Instr :=
  initializeCode ++ examineBit ++ [scanBranch] ++ scanLatch ++ [.b 80] ++
  Product.square.prepare ++ [Product.square.call] ++ examineBit ++ [.tbz .W32 false .x10 0 24] ++
  Product.multiply.prepare ++ [Product.multiply.call, .b 20] ++ copySquare ++
  [decrement, .bCond .GE (-72#64)] ++ finish

theorem power_exact :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some powerProgram := by
  decide +kernel

theorem initialize_fetched : checkStraightLine powerImage 0 initializeCode = true := by decide +kernel

theorem Product.preparation_fetched (p : Product) :
    checkStraightLine powerImage p.prepareOffset p.prepare = true := by
  cases p <;> decide +kernel

theorem Product.call_fetched (p : Product) :
    decodeAt powerImage (p.prepareOffset + 12) = some p.call := by
  cases p <;> decide +kernel

theorem copy_square_fetched : checkStraightLine powerImage 0xb0 copySquare = true := by decide +kernel

theorem finish_fetched : checkStraightLine powerImage 0xc8 finish = true := by decide +kernel

end Crypto.Kzg.FrPow.ARM64
