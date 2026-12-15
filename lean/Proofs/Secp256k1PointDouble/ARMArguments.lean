import Proofs.Secp256k1PointDouble.Code
import Proofs.P256PointLoad.ARMCall

namespace Crypto.Secp256k1.PointDouble.ARM64

open Arm64 (Instr Reg State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine call_state)
open PointDoubleImage.ARM64 (instructions callSites)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def codeImage := routineImage instructions

def argumentAddress (s : State) (slot : Slot) : BitVec 64 :=
  if slot.val = 9 then s.readReg64 .x27
  else s.sp + (BitVec.ofNat 12 (32 * slot.val)).zeroExtend 64

structure Prepared (op : Operation) (s t : State) : Prop where
  output : t.readReg64 .x3 = argumentAddress s op.dst
  left : t.readReg64 .x0 = argumentAddress s op.left
  right : t.readReg64 .x1 = argumentAddress s op.right
  modulus : t.readReg64 .x2 = s.readReg64 .x28
  parentOutput : t.readReg64 .x19 = s.readReg64 .x19
  parentCoefficient : t.readReg64 .x27 = s.readReg64 .x27
  parentModulus : t.readReg64 .x28 = s.readReg64 .x28
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  pc : t.pc = s.pc + 16#64

theorem prepare (op : Operation) (s : State) :
    Prepared op s (runDecoded (arguments op) s) := by
  by_cases dst : op.dst.val = 9 <;> by_cases left : op.left.val = 9 <;> by_cases right : op.right.val = 9 <;>
    constructor <;> simp (config := {decide := true}) [arguments, argument, move, argumentAddress,
      dst, left, right, runDecoded, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0,
      Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x19, Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.xzr,
      addWithCarry64_add, BitVec.add_assoc]

abbrev CallIndex := Fin 18

def operation (i : CallIndex) : Operation := schedule[i.val]'(i.isLt)
def callOffset (i : CallIndex) : Nat := callSites[i.val]!
def argumentOffset (i : CallIndex) : Nat := callOffset i - 16

def jump (i : CallIndex) : Instr :=
  .bl (BitVec.ofInt 64 (target (operation i).kind - (callOffset i : Int)))

theorem call_checked (i : CallIndex) :
    checkStraightLine codeImage (argumentOffset i) (arguments (operation i)) = true ∧
      Crypto.Poly1305.ARM64.decodeAt codeImage (callOffset i) = some (jump i) := by
  have all : ∀ j : CallIndex,
      checkStraightLine codeImage (argumentOffset j) (arguments (operation j)) = true ∧
      Crypto.Poly1305.ARM64.decodeAt codeImage (callOffset j) = some (jump j) := by decide +kernel
  exact all i

end Crypto.Secp256k1.PointDouble.ARM64
