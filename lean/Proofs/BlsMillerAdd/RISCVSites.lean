import Proofs.BlsMillerAdd.RISCVImage
import Proofs.BlsMillerAdd.Plan
import Proofs.BlsMiller.Run
import Proofs.Poly1305.RISCV64Replay

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 18000000

namespace Crypto.BlsMillerAdd.RISCV64
open Crypto.BlsMillerAdd.Image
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
  | .work => 21

def address (d : Reg) (k : Slot) : NativeOp :=
  ptr d (bankReg k.bank) (96 * k.index)

def arguments (stage : Stage) : List NativeOp :=
  [address 10 stage.left] ++
  match stage.op with
  | .square | .neg => [address 11 stage.out]
  | .scaleX => [ptr 11 20 0, address 12 stage.out]
  | .scaleY => [ptr 11 20 48, address 12 stage.out]
  | _ => [address 11 stage.right, address 12 stage.out]

def delta : BlsMiller.Op → Int
  | .add => 0
  | .sub => riscvSubDelta
  | .square => riscvSquareDelta
  | .mul => riscvMulDelta
  | .neg => riscvNegDelta
  | .scaleX | .scaleY => riscvScaleDelta

def call (s : Stage) (site : Nat) : NativeOp :=
  .core (.core (.jal 1#5 (BitVec.ofInt 64 (delta s.op - site))))

def schedule : Schedule :=
  ⟨fun off s site =>
    s.fresh && decide (s.op ≠ .add) && (off + ((arguments s).foldl (fun n op => n + op.width) 0) == site) &&
    (site % 2 == 0) && checkFragment riscvInstructions off ((arguments s ++ [call s site]).map .core),
    fun site => site + 4⟩

def lineSites : List (Stage × Nat) := List.zip stages riscvCalls

theorem line_plan_exact : lineSites.map Prod.fst = stages := rfl

theorem line_sites :
    schedule.valid lineSites 38 216 = true := by
  decide +kernel

#print axioms line_plan_exact
#print axioms line_sites

end Crypto.BlsMillerAdd.RISCV64
