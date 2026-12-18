import Proofs.BlsMillerDouble.RISCVImage
import Proofs.BlsMillerDouble.Plan
import Proofs.BlsMiller.Gate
import Proofs.Poly1305.RISCV64Replay

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 18000000

namespace Crypto.BlsMillerDouble.RISCV64
open Crypto.BlsMillerDouble.Image
open Crypto.BlsMiller

open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (scalar)

local notation "NativeOp" => Crypto.Poly1305.RISCV64.Op
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def ptr (d src : Reg) (off : Nat) : NativeOp :=
  if off = 0 then scalar (.add d 0 src) 2 else scalar (.addi d src (BitVec.ofNat 64 off)) 4

def bankReg : Bank → Reg
  | .state => 18
  | .affine => 19
  | .line => 9
  | .work => 20

def address (d : Reg) (k : Slot) : NativeOp :=
  ptr d (bankReg k.bank) (96 * k.index)

def arguments (stage : Stage) : List NativeOp :=
  [address 10 stage.left] ++
  match stage.op with
  | .square | .neg => [address 11 stage.out]
  | .scaleX => [ptr 11 19 0, address 12 stage.out]
  | .scaleY => [ptr 11 19 48, address 12 stage.out]
  | _ => [address 11 stage.right, address 12 stage.out]

def delta : BlsMiller.Op → Int
  | .add => riscvAddDelta
  | .sub => riscvSubDelta
  | .square => riscvSquareDelta
  | .mul => riscvMulDelta
  | .neg => riscvNegDelta
  | .scaleX | .scaleY => riscvScaleDelta

def call (s : Stage) (site : Nat) : NativeOp :=
  .core (.core (.jal 1#5 (BitVec.ofInt 64 (delta s.op - site))))

def schedule : Schedule :=
  ⟨fun off s site =>
    s.allowed false && (off + ((arguments s).foldl (fun n op => n + op.width) 0) == site) &&
    (site % 2 == 0) && checkFragment riscvInstructions off ((arguments s ++ [call s site]).map .core),
    fun site => site + 4⟩

def firstSites : List (Stage × Nat) := List.zip first riscvCalls

theorem first_plan_exact : firstSites.map Prod.fst = first := rfl

theorem first_sites :
    schedule.valid firstSites 32 240 = true := by
  decide +kernel

def remainingSites : List (Stage × Nat) := List.zip remaining (riscvCalls.drop 15)

theorem remaining_plan_exact : remainingSites.map Prod.fst = remaining := rfl

theorem remaining_sites :
    schedule.valid remainingSites 268 484 = true := by
  decide +kernel

#print axioms first_plan_exact
#print axioms first_sites
#print axioms remaining_plan_exact
#print axioms remaining_sites

end Crypto.BlsMillerDouble.RISCV64
