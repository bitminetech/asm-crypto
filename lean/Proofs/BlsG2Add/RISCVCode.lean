import Models.BlsG2AddImage
import Proofs.BlsG2Add.Plan
import Proofs.BlsG2Double.RISCVCode
import Proofs.ModularAdd.RISCVSail

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.BlsG2Double (Callee)
open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op scalar savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def aesOps (ops : List Op) : List Crypto.AES128CTR.RISCV64.Op := ops.map .core

def capture : List Op :=
  (scalar (.addi 2 2 (-1168#64)) 4 ::
    frameSlots.map (fun slot => scalar (.store .double slot.register 2 (savedOffset 1056 slot)) 4)) ++
    [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2, scalar (.add 19 0 12) 2]

def address (reg : Reg) : Operand → Op
  | .first i =>
    if i.val = 0 then scalar (.add reg 0 9) 2 else scalar (.addi reg 9 (BitVec.ofNat 64 (96*(Fin.val i)))) 4
  | .second i =>
    if i.val = 0 then scalar (.add reg 0 18) 2 else scalar (.addi reg 18 (BitVec.ofNat 64 (96*(Fin.val i)))) 4
  | .temporary i =>
    if i.val = 0 then scalar (.add reg 0 2) 2 else scalar (.addi reg 2 (BitVec.ofNat 64 (96*(Fin.val i)))) 2

def arguments (stage : Stage) : List Op :=
  [address 10 stage.left] ++
    if stage.callee = .square then [address 11 (.temporary stage.output)]
    else [address 11 stage.right, address 12 (.temporary stage.output)]

def delta : Callee → Int
  | .add => riscvAddDelta
  | .sub => riscvSubDelta
  | .square => riscvSquareDelta
  | .mul => riscvMulDelta

def call (stage : Stage) (offset : Nat) : Op :=
  .core (.core (.jal 1#5 (BitVec.ofInt 64 (delta stage.callee - offset))))

def sites : List (Stage × Nat) := List.zip (projections ++ generic) riscvCalls

theorem stage_sites : sites.all
    (fun (stage, offset) =>
      checkFragment riscvInstructions (offset - ((arguments stage).map Op.width).sum)
        (aesOps (arguments stage ++ [call stage offset]))) = true := by decide +kernel

theorem entry_and_double :
    checkFragment riscvInstructions 0 (aesOps capture) = true ∧
    checkFragment riscvInstructions 450 (aesOps [address 10 (.first 0),address 11 (.temporary 0),
      .core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvDoubleDelta - 454))))]) = true := by decide +kernel

end Crypto.BlsG2Add.RISCV64
