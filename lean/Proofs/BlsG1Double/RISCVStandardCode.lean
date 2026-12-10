import Models.BlsG1DoubleStandardImage
import Proofs.BlsG1Double.StandardPlan
import Proofs.Poly1305.RISCV64Replay
import Proofs.Poly1305.RISCV64CallerFrame

set_option autoImplicit false
set_option maxRecDepth 17000

namespace Crypto.BlsG1Double.Standard.RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)

def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  Crypto.Poly1305.RISCV64.scalar op width

def enter : List Op :=
  scalar (.addi 2 2 (-592#64)) 4 ::
    frameSlots.map (fun slot =>
      let offset := savedOffset 480 slot
      scalar (.store .double slot.register 2 offset) (if offset.toNat < 512 then 2 else 4))

def capture : List Op := enter ++
  [scalar (.add 9 0 11) 2, scalar (.add 18 0 10) 2]

def address (reg : Reg) : Operand → Op
  | .input i =>
    if i.val = 0 then scalar (.add reg 0 18) 2
    else scalar (.addi reg 18 (BitVec.ofNat 64 (48 * i.val))) 4
  | .temporary i =>
    if i.val = 0 then scalar (.add reg 0 2) 2
    else scalar (.addi reg 2 (BitVec.ofNat 64 (48 * i.val))) 2

def arguments (stage : Stage) : List Op :=
  [address 10 stage.left, address 11 stage.right, address 12 (.temporary stage.output)]

def Operation.delta : Operation → Int
  | .add => Crypto.BlsG1Double.StandardImage.riscvAddDelta
  | .sub => Crypto.BlsG1Double.StandardImage.riscvSubDelta
  | .mul => Crypto.BlsG1Double.StandardImage.riscvMulDelta

def call (stage : Stage) (offset : Nat) : Op :=
  .core (.core (.jal 1#5 (BitVec.ofInt 64 (Operation.delta stage.operation - offset))))

def operations : List Op :=
  (List.zipWith (fun stage offset => arguments stage ++ [call stage offset]) stages Crypto.BlsG1Double.StandardImage.riscvCalls).flatten

def testArgs : List Op :=
  [scalar (.addi 29 18 96#64) 4, scalar (.addi 7 0 6#64) 2, scalar (.addi 5 0 0#64) 2]

def testCycle : List Op :=
  [scalar (.load .double 6 29 0#64) 4, scalar (.or 5 5 6) 4,
   scalar (.addi 29 29 8#64) 2, scalar (.addi 7 7 (-1#64)) 2,
   scalar (.branch .ne 7 0 (-12#64)) 4]

def selectArgs : List Op :=
  [.sltu 5 0 5, .core (.core (.sub 5 0 5)), scalar (.add 29 0 18) 2,
   scalar (.add 30 0 9) 2, scalar (.addi 31 2 336#64) 4, scalar (.addi 7 0 18#64) 2]

def selectCycle : List Op :=
  [scalar (.load .double 6 29 0#64) 4, scalar (.load .double 28 31 0#64) 4,
   scalar (.xor 28 28 6) 4, scalar (.and 28 28 5) 4, scalar (.xor 6 6 28) 4,
   scalar (.store .double 6 30 0#64) 4,
   scalar (.addi 29 29 8#64) 2, scalar (.addi 30 30 8#64) 2, scalar (.addi 31 31 8#64) 2,
   scalar (.addi 7 7 (-1#64)) 2, scalar (.branch .ne 7 0 (-32#64)) 4]

def release : List Op :=
  [scalar (.addi 10 0 0#64) 2] ++ frameSlots.map (fun slot =>
    let offset := savedOffset 480 slot
    scalar (.load .double slot.register 2 offset) (if offset.toNat < 512 then 2 else 4)) ++
  [scalar (.addi 2 2 592#64) 4, scalar .ret 2]
def code : List Op := capture ++ operations ++ testArgs ++ testCycle ++ selectArgs ++ selectCycle ++ release

theorem exact_code :
    (Crypto.BlsG1Double.StandardImage.riscvInstructions.take code.length).mapM decodeChunk = some code := by
  decide +kernel

end Crypto.BlsG1Double.Standard.RISCV64
