import Models.BlsG1AddAffineImage
import Proofs.BlsG1AddAffine.Plan
import Proofs.BlsG1Double.RISCVCode

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.BlsG1Double (Operation)
open Crypto.Poly1305.RISCV64 (Op decodeChunk savedOffset scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Keccak256 (instructionAt)

def decoded := Crypto.Poly1305.RISCV64.decoded riscvInstructions
def decodeAt := instructionAt decoded

def enter : List Op :=
  scalar (.addi 2 2 (-736#64)) 4 ::
    frameSlots.map (fun slot => scalar (.store .double slot.register 2 (savedOffset 624 slot)) 4)

def capture : List Op := enter ++
  [scalar (.add 9 0 12) 2, scalar (.add 18 0 10) 2, scalar (.add 19 0 11) 2]

def inputAddress (reg source : Reg) (index : Nat) : Op :=
  if index = 0 then scalar (.add reg 0 source) 2
  else scalar (.addi reg source (BitVec.ofNat 64 (48 * index))) 4

def address (reg : Reg) : Operand → Op
  | .first i => inputAddress reg 18 i.val
  | .second i => inputAddress reg 19 i.val
  | .temporary i =>
    if i.val = 0 then scalar (.add reg 0 2) 2
    else scalar (.addi reg 2 (BitVec.ofNat 64 (48 * i.val))) 2

def arguments (stage : Stage) : List Op :=
  [address 10 (.temporary stage.output), address 11 stage.left, address 12 stage.right]

def delta : Operation → Int
  | .add => riscvAddDelta
  | .sub => riscvSubDelta
  | .mul => riscvMulDelta

def linkedCall (target : Int) (offset : Nat) : Op :=
  .core (.core (.jal 1 (BitVec.ofInt 64 (target - offset))))

def call (stage : Stage) (offset : Nat) : Op := linkedCall (delta stage.operation) offset

def projectionSites : List (Stage × Nat) := List.zip projectionStages (riscvCalls.take 4)
def genericSites : List (Stage × Nat) := List.zip genericStages (riscvCalls.drop 5)

def matchesAt : Nat → List Op → Bool
  | _, [] => true
  | offset, inst :: rest => decide (decodeAt offset = some inst) && matchesAt (offset + inst.width) rest

def checkedSites : List (Stage × Nat) → Nat → Nat → Bool
  | [], start, end_ => start == end_
  | (stage, site) :: rest, start, end_ =>
    (site == start + ((arguments stage).map Op.width).sum) &&
      matchesAt start (arguments stage ++ [call stage site]) && checkedSites rest (site + 4) end_

def nonzero (src : Reg) (offset target : Nat) : Op :=
  scalar (.branch .ne src 0 (BitVec.ofInt 64 ((target : Int) - offset))) 4

def compareArgs (left : Nat) (right : BitVec 64) : List Op :=
  [inputAddress 29 18 left, scalar (.addi 30 2 right) 4, scalar (.addi 7 0 6) 2, scalar (.addi 5 0 0) 2]

def compareCycle : List Op :=
  [scalar (.load .double 6 29 0) 4, scalar (.load .double 28 30 0) 4,
   scalar (.xor 6 6 28) 4, scalar (.or 5 5 6) 4,
   scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2,
   scalar (.addi 7 7 (-1)) 2, scalar (.branch .ne 7 0 (-22)) 4]

def release : List Op :=
  scalar (.addi 10 0 0) 2 ::
    frameSlots.map (fun slot => scalar (.load .double slot.register 2 (savedOffset 624 slot)) 4) ++
    [scalar (.addi 2 2 736) 4, scalar .ret 2]

theorem field_sites :
    checkedSites projectionSites 0x98 0xc8 = true ∧ projectionSites.map Prod.fst = projectionStages ∧
    checkedSites genericSites 0x17e 0x256 = true ∧ genericSites.map Prod.fst = genericStages := by
  decide +kernel

theorem local_sites :
    matchesAt 0 capture = true ∧
    matchesAt 0x3e (Crypto.BlsG1Double.RISCV64.testArgs ++ Crypto.BlsG1Double.RISCV64.testCycle ++
      [nonzero 5 0x56 0x98]) = true ∧
    matchesAt 0xc8 (compareArgs 0 48 ++ compareCycle ++ [nonzero 5 0xec 0x17e]) = true ∧
    matchesAt 0xf0 (compareArgs 1 96 ++ compareCycle ++ [nonzero 5 0x116 0x124]) = true ∧
    matchesAt 0x11a [scalar (.add 10 0 9) 2, scalar (.add 11 0 18) 2, linkedCall riscvDoubleDelta 0x11e] = true ∧
    matchesAt 0x270 release = true := by decide +kernel

end Crypto.BlsG1AddAffine.RISCV64
