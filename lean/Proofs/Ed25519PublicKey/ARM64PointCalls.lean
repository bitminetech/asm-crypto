import Proofs.Ed25519PublicKey.RISCV64PointCalls
import Proofs.Poly1305.ARM64Replay
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (DataArg PointCall PointOperation FieldOperation additionCalls doublingCalls)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine decodeAt)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave)

def pointImage : PointOperation → List (Array UInt8)
  | .addition => Ed25519PublicKeyImage.ARM64.point_add
  | .doubling => Ed25519PublicKeyImage.ARM64.point_double

def pointProgram (op : PointOperation) := routineImage (pointImage op)

def callSite : PointOperation → Nat → Nat
  | .addition, i => 244 + 16 * i
  | .doubling, i => 148 + 16 * i

def fieldTarget : PointOperation → FieldOperation → Nat
  | .addition, .add => 2848
  | .addition, .sub => 2944
  | .addition, .mul => 2256
  | .doubling, .add => 2288
  | .doubling, .sub => 2384
  | .doubling, .mul => 1696

def prepareAddress (p : DataArg) (destination : Arm64.Reg) : Arm64.Instr :=
  match p with
  | .stack offset => .addSubImm .W64 .ADD destination .sp (BitVec.ofNat 12 offset) false
  | .result 0 => .logicalShift .W64 .ORR destination .xzr .x19 .LSL 0
  | .result offset => .addSubImm .W64 .ADD destination .x19 (BitVec.ofNat 12 offset) false

def pointArgs (call : PointCall) : List Arm64.Instr :=
  [prepareAddress call.destination .x0, prepareAddress call.left .x1,
    match call.right with
    | .data input => prepareAddress input .x2
    | .twiceCoefficient => .adr false .x2 2744#64]

def fieldBranch (op : PointOperation) (i : Nat) (call : PointCall) : Arm64.Instr :=
  .bl (BitVec.ofNat 64 (fieldTarget op call.operation) - BitVec.ofNat 64 (callSite op i))

private def checked (op : PointOperation) (pair : Nat × PointCall) : Bool :=
  checkStraightLine (pointProgram op) (callSite op pair.1 - 12) (pointArgs pair.2) &&
  (decodeAt (pointProgram op) (callSite op pair.1) == some (fieldBranch op pair.1 pair.2))

set_option maxRecDepth 8192 in
theorem pointCalls_decodes :
    (additionCalls.zipIdx.map Prod.swap).all (checked .addition) = true ∧
    (doublingCalls.zipIdx.map Prod.swap).all (checked .doubling) = true := by decide +kernel

def coreLocals : PointOperation → BitVec 12
  | .addition => 576#12
  | .doubling => 384#12

def pointRestoreOffset : PointOperation → Nat
  | .addition => 520
  | .doubling => 360

theorem pointFrames_decode (op : PointOperation) :
    checkStraightLine (pointProgram op) 0 (callerEnter (coreLocals op)) = true ∧
      checkStraightLine (pointProgram op) (pointRestoreOffset op)
        (callerLeave (coreLocals op)) = true := by cases op <;> decide +kernel

end Crypto.Ed25519.PublicKey.ARM64
