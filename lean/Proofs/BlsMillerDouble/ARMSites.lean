import Proofs.BlsMillerDouble.ARMImage
import Proofs.BlsMillerDouble.Plan
import Proofs.BlsMiller.Gate
import Proofs.Poly1305.ARM64Replay

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 18000000

namespace Crypto.BlsMillerDouble.ARM64
open Crypto.BlsMillerDouble.Image
open Crypto.BlsMiller

open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)

def program := routineImage arm64Instructions

def ptr (d src : Arm64.Reg) (off : Nat) := addImm d src (BitVec.ofNat 12 off)

def bankReg : Bank → Arm64.Reg
  | .state => .x20
  | .affine => .x21
  | .line => .x19
  | .work => .x22

def address (d : Arm64.Reg) (k : Slot) : Arm64.Instr :=
  ptr d (bankReg k.bank) (96 * k.index)

def arguments (stage : Stage) : List Arm64.Instr :=
  [address .x0 stage.left] ++
  match stage.op with
  | .square | .neg => [address .x1 stage.out]
  | .scaleX => [ptr .x1 .x21 0, address .x2 stage.out]
  | .scaleY => [ptr .x1 .x21 48, address .x2 stage.out]
  | _ => [address .x1 stage.right, address .x2 stage.out]

def delta : BlsMiller.Op → Int
  | .add => arm64AddDelta
  | .sub => arm64SubDelta
  | .square => arm64SquareDelta
  | .mul => arm64MulDelta
  | .neg => arm64NegDelta
  | .scaleX | .scaleY => arm64ScaleDelta

def call (s : Stage) (site : Nat) : Arm64.Instr :=
  .bl (BitVec.ofInt 64 (delta s.op - site))

def schedule : Schedule :=
  ⟨fun off s site =>
    s.allowed false && (off + 4 * (arguments s).length == site) && (site % 4 == 0) &&
    decide (site < 2^64) && checkStraightLine program off (arguments s) &&
    decide (decodeAt program site = some (call s site)), fun site => site + 4⟩

def firstSites : List (Stage × Nat) := List.zip first arm64Calls

theorem first_plan_exact : firstSites.map Prod.fst = first := rfl

theorem first_sites :
    schedule.valid firstSites 48 272 = true := by
  decide +kernel

def remainingSites : List (Stage × Nat) := List.zip remaining (arm64Calls.drop 15)

theorem remaining_plan_exact : remainingSites.map Prod.fst = remaining := rfl

theorem remaining_sites :
    schedule.valid remainingSites 360 588 = true := by
  decide +kernel

#print axioms first_plan_exact
#print axioms first_sites
#print axioms remaining_plan_exact
#print axioms remaining_sites

end Crypto.BlsMillerDouble.ARM64
