import Proofs.Secp256k1PointAffine.ARMLinked
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 (Instr Reg State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (checkStraightLine)

set_option maxHeartbeats 6500000
set_option maxRecDepth 14000

def enter : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-48#64)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x19 .x20 (.Offset .sp 16),
   .stp .W64 .x21 .x22 (.Offset .sp 32),
   .addSubImm .W64 .SUB .sp .sp 96 false]

def leave : List Instr :=
  [.addSubImm .W64 .ADD .sp .sp 96 false,
   .ldp .W64 false .x21 .x22 (.Offset .sp 32),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 48), .ret .lr]

def savePointers : List Instr :=
  [move .x19 .x1, move .x20 .x0, .adr false .x21 0x5b4#64]

def initializeOne : List Instr :=
  [.moveWide .W64 .MOVZ .x9 1 0,
    .stp .W64 .x9 .xzr (.Offset .sp 32), .stp .W64 .xzr .xzr (.Offset .sp 48)]

def powerArguments : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x20 64 false, .adr false .x1 0x6f0#64,
    move .x2 .x21, .addSubImm .W64 .ADD .x3 .sp 0 false]

def powerJump : Instr := .bl 84#64

def callOffset (i : ProductIndex) : Nat := 80 + 20 * i.val

def argumentOffset (i : ProductIndex) : Nat := callOffset i - 16

def jump (i : ProductIndex) : Instr :=
  .bl (BitVec.ofNat 64 (multiplyOffset - callOffset i))

theorem frame_checked :
    checkStraightLine wrapperImage 0 (enter ++ savePointers) = true ∧
    checkStraightLine wrapperImage 32 initializeOne = true ∧
    checkStraightLine wrapperImage 44 powerArguments = true ∧
    Crypto.Poly1305.ARM64.decodeAt wrapperImage 60 = some powerJump ∧
    checkStraightLine wrapperImage 124 leave = true := by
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
  | .decoded => s.sp + 64#64

structure FrameRegisters (s t : State) : Prop where
  stack : t.sp = s.sp
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  modulus : t.readReg64 .x21 = s.readReg64 .x21
  x23 : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  x24 : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  x25 : t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25)
  x26 : t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26)
  x27 : t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27)
  x28 : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)

structure Prepared (op : Product) (s t : State) : Prop where
  output : t.readReg64 .x3 = slotAddress s op.output
  left : t.readReg64 .x0 = slotAddress s op.left
  right : t.readReg64 .x1 = slotAddress s op.right
  modulus : t.readReg64 .x2 = s.readReg64 .x21
  frame : FrameRegisters s t
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 16#64
  live : t.status = s.status

theorem prepare_product (i : ProductIndex) (s : State) :
    Prepared (product i) s (runDecoded (arguments (product i)) s) := by
  have casesI : ∀ k : ProductIndex, k = 0 ∨ k = 1 ∨ k = 2 := by decide +kernel
  rcases casesI i with rfl | rfl | rfl <;>
    dsimp [product, products] <;>
    refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [arguments, slot, slotAddress, move, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x19,
      Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.xzr, BitVec.add_zero, BitVec.add_assoc]

end Crypto.Secp256k1.PointAffine.ARM64
