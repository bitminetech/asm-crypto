import Models.BlsG1AddImage
import Proofs.BlsFp12Conjugate.RISCVCode
import Proofs.BlsG1Add.Plan
import Proofs.BlsG1Double.RISCVCode

set_option autoImplicit false
set_option maxRecDepth 17000

namespace Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.BlsG1Double (Operation)
open Crypto.Poly1305.RISCV64 (Op decodeChunk savedOffset scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

def enter : List Op :=
  scalar (.addi 2 2 (-832#64)) 4 ::
    frameSlots.map (fun slot => scalar (.store .double slot.register 2 (savedOffset 720 slot)) 4)

def capture : List Op := enter ++
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2, scalar (.add 19 0 12) 2]

def inputAddress (reg src : Reg) (i : Fin 3) : Op :=
  if i.val = 0 then scalar (.add reg 0 src) 2
  else scalar (.addi reg src (BitVec.ofNat 64 (48*i.val))) 4

def address (reg : Reg) : Operand → Op
  | .first i => inputAddress reg 9 i
  | .second i => inputAddress reg 18 i
  | .temporary i =>
    if i.val = 0 then scalar (.add reg 0 2) 2
    else scalar (.addi reg 2 (BitVec.ofNat 64 (48*i.val))) 2

def arguments (stage : Stage) : List Op :=
  [address 10 (.temporary stage.output), address 11 stage.left, address 12 stage.right]

def delta : Operation → Int
  | .add => riscvAddDelta
  | .sub => riscvSubDelta
  | .mul => riscvMulDelta

def linkedCall (target : Int) (offset : Nat) : Op :=
  .core (.core (.jal 1#5 (BitVec.ofInt 64 (target - offset))))

def call (stage : Stage) (offset : Nat) : Op := linkedCall (delta stage.operation) offset

def operations : List Op :=
  (List.zipWith (fun stage offset => arguments stage ++ [call stage offset]) stages riscvCalls).flatten

def doubleArgs : List Op := [address 10 (.temporary 6), scalar (.add 11 0 9) 2]
def doubleCall : Op := linkedCall riscvDoubleDelta 376

def selectArgs : List Op :=
  [scalar (.add 10 0 9) 2, scalar (.add 11 0 18) 2, scalar (.add 12 0 2) 2]
def selectCall : Op := linkedCall riscvSelectDelta 386

def resultCopySetup : List Op :=
  [scalar (.addi 29 2 576#64) 4,scalar (.add 30 0 19) 2,scalar (.addi 7 0 18#64) 2]

def resultCopyLoop : List Op :=
  [scalar (.load .double 28 29 0) 4,scalar (.store .double 28 30 0) 4,scalar (.addi 29 29 8) 2,
   scalar (.addi 30 30 8) 2,scalar (.addi 7 7 (-1#64)) 2,scalar (.branch .ne 7 0 (-14#64)) 4]

def release : List Op :=
  scalar (.addi 10 0 0#64) 2 ::
  frameSlots.map (fun slot => scalar (.load .double slot.register 2 (savedOffset 720 slot)) 4) ++
  [scalar (.addi 2 2 832#64) 4, scalar .ret 2]

def wrapper : List Op :=
  capture ++ operations ++ doubleArgs ++ [doubleCall] ++ selectArgs ++ [selectCall] ++ resultCopySetup ++ resultCopyLoop ++ release

theorem exact_wrapper : riscvInstructions.mapM decodeChunk = some wrapper := by decide +kernel

end Crypto.BlsG1Add.RISCV64
