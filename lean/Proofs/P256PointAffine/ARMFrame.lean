import Proofs.P256PointAffine.ARMLinked
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.P256.PointAffine.ARM64

open Arm64 (Instr Reg State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (checkStraightLine callerEnter callerLeave)

set_option maxHeartbeats 6500000
set_option maxRecDepth 14000

def savePointers : List Instr :=
  [move .x19 .x0, move .x20 .x1, .adr false .x28 0x5a0#64]

def initializeOne : List Instr :=
  [.addSubImm .W64 .ADD .x13 .sp 32 false, .moveWide .W64 .MOVZ .x9 1 0,
    .stp .W64 .x9 .xzr (.Offset .x13 0), .stp .W64 .xzr .xzr (.Offset .x13 16)]

def powerArguments : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0 false, .addSubImm .W64 .ADD .x1 .x20 64 false,
    .adr false .x2 0x6b4#64, move .x3 .x28]

def powerJump : Instr := .bl 116#64

def callOffset (i : ProductIndex) : Nat := 96 + 20 * i.val

def argumentOffset (i : ProductIndex) : Nat := callOffset i - 16

def jump (i : ProductIndex) : Instr :=
  .bl (BitVec.ofNat 64 (multiplyOffset - callOffset i))

theorem frame_checked :
    checkStraightLine wrapperImage 0 (callerEnter 64 ++ savePointers) = true ∧
    checkStraightLine wrapperImage 44 initializeOne = true ∧
    checkStraightLine wrapperImage 60 powerArguments = true ∧
    Crypto.Poly1305.ARM64.decodeAt wrapperImage 76 = some powerJump ∧
    checkStraightLine wrapperImage 160 (callerLeave 64) = true := by
  decide +kernel

theorem product_checked (i : ProductIndex) :
    checkStraightLine wrapperImage (argumentOffset i) (arguments (product i)) = true ∧
    Crypto.Poly1305.ARM64.decodeAt wrapperImage (callOffset i) = some (jump i) := by
  have all : ∀ k : ProductIndex,
      checkStraightLine wrapperImage (argumentOffset k) (arguments (product k)) = true ∧
      Crypto.Poly1305.ARM64.decodeAt wrapperImage (callOffset k) = some (jump k) := by decide +kernel
  exact all i

def slotAddress (s : State) : Operand → BitVec 64
  | .x => s.readReg64 .x20
  | .y => s.readReg64 .x20 + 32#64
  | .outputX => s.readReg64 .x19
  | .outputY => s.readReg64 .x19 + 32#64
  | .inverse => s.sp
  | .rawOne => s.sp + 32#64

structure FrameRegisters (s t : State) : Prop where
  stack : t.sp = s.sp
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  modulus : t.readReg64 .x28 = s.readReg64 .x28

structure Prepared (op : Product) (s t : State) : Prop where
  output : t.readReg64 .x0 = slotAddress s op.output
  left : t.readReg64 .x1 = slotAddress s op.left
  right : t.readReg64 .x2 = slotAddress s op.right
  modulus : t.readReg64 .x3 = s.readReg64 .x28
  frame : FrameRegisters s t
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 16#64
  live : t.status = s.status

theorem prepare_product (i : ProductIndex) (s : State) :
    Prepared (product i) s (runDecoded (arguments (product i)) s) := by
  have casesI : ∀ k : ProductIndex, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide +kernel
  rcases casesI i with rfl | rfl | rfl | rfl <;>
    dsimp [product, products] <;>
    refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [arguments, slot, slotAddress, move, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x19,
      Arm64.Reg.x20, Arm64.Reg.x28, Arm64.Reg.xzr, BitVec.add_zero, BitVec.add_assoc]

end Crypto.P256.PointAffine.ARM64
