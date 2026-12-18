import Proofs.BlsMillerAdd.ARMImage
import Proofs.BlsMillerAdd.Plan
import Proofs.BlsMiller.Run
import Proofs.Poly1305.ARM64Replay

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 18000000

namespace Crypto.BlsMillerAdd.ARM64
open Crypto.BlsMillerAdd.Image
open Crypto.BlsMiller

open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)

def program := routineImage arm64Instructions

def ptr (d src : Arm64.Reg) (off : Nat) := addImm d src (BitVec.ofNat 12 off)

def bankReg : Bank → Arm64.Reg
  | .state => .x20
  | .affine => .x21
  | .line => .x19
  | .work => .x23

def address (d : Arm64.Reg) (k : Slot) : Arm64.Instr :=
  ptr d (bankReg k.bank) (96 * k.index)

def arguments (stage : Stage) : List Arm64.Instr :=
  [address .x0 stage.left] ++
  match stage.op with
  | .square | .neg => [address .x1 stage.out]
  | .scaleX => [ptr .x1 .x22 0, address .x2 stage.out]
  | .scaleY => [ptr .x1 .x22 48, address .x2 stage.out]
  | _ => [address .x1 stage.right, address .x2 stage.out]

def delta : BlsMiller.Op → Int
  | .add => 0
  | .sub => arm64SubDelta
  | .square => arm64SquareDelta
  | .mul => arm64MulDelta
  | .neg => arm64NegDelta
  | .scaleX | .scaleY => arm64ScaleDelta

def call (s : Stage) (site : Nat) : Arm64.Instr :=
  .bl (BitVec.ofInt 64 (delta s.op - site))

def schedule : Schedule :=
  ⟨fun off s site =>
    s.fresh && decide (s.op ≠ .add) && (off + 4 * (arguments s).length == site) && (site % 4 == 0) &&
    decide (site < 2^64) && checkStraightLine program off (arguments s) &&
    decide (decodeAt program site = some (call s site)), fun site => site + 4⟩

def lineSites : List (Stage × Nat) := List.zip stages arm64Calls

theorem line_plan_exact : lineSites.map Prod.fst = stages := rfl

theorem line_sites :
    schedule.valid lineSites 52 252 = true := by
  decide +kernel

#print axioms line_plan_exact
#print axioms line_sites

end Crypto.BlsMillerAdd.ARM64
