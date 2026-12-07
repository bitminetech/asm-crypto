import Proofs.P256PointLoad.ARMCheck
import Proofs.Poly1305.ARM64MacFragments

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (Reg State Instr)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (checkStraightLine call_state)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

inductive FieldOp where
  | mul | add | sub
  deriving DecidableEq, Repr

inductive FieldAddress where
  | stack (offset : BitVec 12)
  | output (offset : BitVec 12)
  | constant (offset : BitVec 12)
  | coefficient
  deriving DecidableEq, Repr

structure FieldCall where
  first : Nat
  delta : BitVec 64
  operation : FieldOp
  output : FieldAddress
  lhs : FieldAddress
  rhs : FieldAddress
  deriving DecidableEq, Repr

def fieldCalls : List FieldCall := [
  ⟨200, 0xc48, .mul, .output 0, .stack 0, .constant 72⟩,
  ⟨220, 0xc34, .mul, .output 32, .stack 32, .constant 72⟩,
  ⟨264, 0xc08, .mul, .stack 64, .output 0, .output 0⟩,
  ⟨284, 0xbf4, .mul, .stack 0, .stack 64, .output 0⟩,
  ⟨304, 0xf50, .add, .stack 96, .output 0, .output 0⟩,
  ⟨324, 0xf3c, .add, .stack 32, .stack 96, .output 0⟩,
  ⟨344, 0xf88, .sub, .stack 64, .stack 0, .stack 32⟩,
  ⟨364, 0xf14, .add, .stack 0, .stack 64, .coefficient⟩,
  ⟨384, 0xb90, .mul, .stack 96, .output 32, .output 32⟩]

private def fieldAddressCode (dest : Reg) : FieldAddress → Instr
  | .stack offset => .addSubImm .W64 .ADD dest .sp offset false
  | .output offset => if offset = 0 then .logicalShift .W64 .ORR dest .xzr .x19 .LSL 0
      else .addSubImm .W64 .ADD dest .x19 offset false
  | .constant offset => .addSubImm .W64 .ADD dest .x28 offset false
  | .coefficient => .adr false dest 0x10e4#64

def fieldArgs (call : FieldCall) : List Instr :=
  [fieldAddressCode .x0 call.output, fieldAddressCode .x1 call.lhs, fieldAddressCode .x2 call.rhs,
    .logicalShift .W64 .ORR .x3 .xzr .x28 .LSL 0]

def fieldJump (call : FieldCall) : Instr := .bl call.delta

def childOffset : FieldOp → BitVec 64
  | .mul => 0xd20
  | .add => 0x1090
  | .sub => 0x10f0

theorem field_call_images : ∀ call ∈ fieldCalls,
    checkStraightLine codeImage call.first (fieldArgs call) = true ∧
    Crypto.Poly1305.ARM64.decodeAt codeImage (call.first + 16) = some (fieldJump call) ∧
    BitVec.ofNat 64 (call.first + 16) + call.delta = childOffset call.operation := by
  decide +kernel

def argumentAt (s : State) (field : FieldAddress) : BitVec 64 :=
  match field with
  | .stack off => s.sp + off.zeroExtend 64
  | .output off => s.readReg64 .x19 + off.zeroExtend 64
  | .constant off => s.readReg64 .x28 + off.zeroExtend 64
  | .coefficient => s.pc + 0x10ec#64

structure FieldArguments (call : FieldCall) (s t : State) : Prop where
  output : t.readReg64 .x0 = argumentAt s call.output
  lhs : t.readReg64 .x1 = argumentAt s call.lhs
  rhs : t.readReg64 .x2 = argumentAt s call.rhs
  pool : t.readReg64 .x3 = s.readReg64 .x28
  parentOutput : t.readReg64 .x19 = s.readReg64 .x19
  parentInput : t.readReg64 .x20 = s.readReg64 .x20
  parentPool : t.readReg64 .x28 = s.readReg64 .x28
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  pc : t.pc = s.pc + 16#64

theorem field_args_effect (call : FieldCall) (s : State) (selected : call ∈ fieldCalls) :
    FieldArguments call s (runDecoded (fieldArgs call) s) := by
  simp only [fieldCalls, List.mem_cons, List.not_mem_nil, or_false] at selected
  rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> simp (config := {decide := true}) [fieldArgs, fieldAddressCode, argumentAt, runDecoded,
      Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1,
      Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x28, Arm64.Reg.xzr,
      addWithCarry64_add, BitVec.add_assoc]

end Crypto.P256.PointLoad.ARM64
