import Proofs.Secp256k1Sign.ScalarLayout
import Proofs.Secp256k1Sign.ARMCalls

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.Secp256k1.PointDouble.ARM64 (move)

set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

def args (op : Scalar) : List Instr :=
  [addImm .x0 .sp (BitVec.ofNat 12 op.left.offset),
   (match op.right with
    | some b => addImm .x1 .sp (BitVec.ofNat 12 b.offset)
    | none => .adr false .x1 0x1568),
   move .x2 .x26,addImm .x3 .sp (BitVec.ofNat 12 op.dst.offset)]

def argsWidth (_op : Scalar) : Nat := 16

def argsOffset (j : Fin 9) : Nat := site (scalarSite16 j) - argsWidth (scalarAt j)

def argsFirst (j : Fin 9) : Nat := 247 + 5 * j.val

theorem args_bytes (os) : ∀ j : Fin 9,
    span os (argsFirst j) (args (scalarAt j)).length = args (scalarAt j) ∧
    argsOffset j + argsWidth (scalarAt j) = site (scalarSite16 j) ∧
    ((scalarAt j).right = none → argsOffset j + 0x156c = 0x19c0) := by
  cases os <;> decide +kernel

structure ScalarPrepared (op : Scalar) (s t : State) : Prop where
  lhs : t.readReg64 .x0 = s.sp + BitVec.ofNat 64 op.left.offset
  rhs : t.readReg64 .x1 = match op.right with
    | some b => s.sp + BitVec.ofNat 64 b.offset
    | none => s.pc + 0x156c#64
  modulus : t.readReg64 .x2 = s.readReg64 .x26
  output : t.readReg64 .x3 = s.sp + BitVec.ofNat 64 op.dst.offset
  pc : t.pc = s.pc + BitVec.ofNat 64 (argsWidth op)
  memory : t.mem = s.mem
  live : t.status = s.status
  stack : t.sp = s.sp
  saved : ∀ r : BitVec 5, 4#5 ≤ r → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

private theorem extend (c : Cell) : (BitVec.ofNat 12 c.offset).zeroExtend 64 = BitVec.ofNat 64 c.offset := by
  cases c <;> decide +kernel

theorem args_effect (op : Scalar) (s : State) :
    ScalarPrepared op s (runDecoded (args op) s) := by
  rcases op with ⟨left,_ | b,dst⟩ <;> constructor
  all_goals try
    intro r hr
    have h0 : r ≠ 0#5 := by bv_omega
    have h1 : r ≠ 1#5 := by bv_omega
    have h2 : r ≠ 2#5 := by bv_omega
    have h3 : r ≠ 3#5 := by bv_omega
  all_goals simp (config := {decide := true}) [args,argsWidth,runDecoded,addImm,move,execInstWithSvc,
    execAddSubImm,evalAddSub,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,addWithCarry64_add,extend, *]

end Crypto.Secp256k1.Sign.ARM64
