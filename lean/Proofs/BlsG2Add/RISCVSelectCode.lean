import Proofs.BlsG2Add.RISCVPlanRun
import Proofs.BlsG2Double.RISCVLoops

set_option autoImplicit false
set_option maxRecDepth 21000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (Reg Addr)
open Crypto.Poly1305.RISCV64 (Op scalar savedOffset)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

def readQ (d b : Reg) (width : Nat) := scalar (.load .double d b 0) width
def writeQ (d b : Reg) (width : Nat) := scalar (.store .double d b 0) width
def imm (d b : Reg) (n : Addr) (width : Nat) := scalar (.addi d b n) width
def move (d b : Reg) := scalar (.add d 0 b) 2

def negate (d : Reg) : Op := .core (.core (.sub d 0 d))

def masked (d : Reg) : List Crypto.AES128CTR.RISCV64.Op := [.setIfZero d 5,.core (negate d)]

def testSetup (r : Reg) : List Op := [imm 29 r 192 4,imm 7 0 12 2,imm 5 0 0 2]

def zeroSetup : List Crypto.AES128CTR.RISCV64.Op :=
  [.xorImmediate 20 20 (-1#64)] ++ aesOps [imm 24 2 288 4,move 30 24,imm 7 0 36 4]

def zeroCycle : List Op := [writeQ 0 30 4,imm 30 30 8 2,imm 7 7 (-1#64) 2,
  scalar (.branch .ne 7 0 (-8#64)) 4]

def oneSetup : List Op :=
  let disp := (riscvMontgomeryOneDelta - 56 - 548 : Int)
  let high := (disp + 2048) / 4096 * 4096
  [scalar (.auipc 14 (BitVec.ofInt 64 high)) 4,imm 14 14 (BitVec.ofInt 64 (disp - high)) 4,
    imm 14 14 56 4,move 15 24,imm 12 0 6 2]

def oneCycle : List Op :=
  [readQ 13 14 2,writeQ 13 15 2,scalar (.store .double 13 15 96) 2,
   imm 14 14 8 2,imm 15 15 8 2,imm 12 12 (-1#64) 2,scalar (.branch .ne 12 0 (-12#64)) 2]

def selectionSetup : List Op :=
  [move 10 21,move 11 20,move 14 23,move 15 22,imm 28 2 768 4,move 29 2,imm 30 0 36 4]

def selectWith (src mask : Reg) (width : Nat) : List Op :=
  [readQ 13 src width,scalar (.xor 13 13 12) 2,scalar (.and 13 13 mask) 2,scalar (.xor 12 12 13) 2]

def selectCycle : List Op :=
  [readQ 12 24 4] ++ selectWith 29 10 4 ++ selectWith 28 11 4 ++ selectWith 9 14 2 ++ selectWith 18 15 4 ++
  [writeQ 12 19 4,imm 24 24 8 2,imm 29 29 8 2,imm 28 28 8 2,imm 9 9 8 2,imm 18 18 8 2,imm 19 19 8 2,
    imm 30 30 (-1#64) 2,scalar (.branch .ne 30 0 (-60#64)) 4]

def release : List Op := [imm 10 0 0 2] ++
  frameSlots.map (fun slot => scalar (.load .double slot.register 2 (savedOffset 1056 slot)) 4) ++
  [imm 2 2 1168 4,scalar .ret 2]

def compareSetup (left right : Addr) : List Op :=
  [imm 29 2 left 4,imm 30 2 right 4,imm 7 0 12 2,imm 5 0 0 2]

def compareCycle : List Op :=
  [readQ 6 29 4,readQ 28 30 4,scalar (.xor 6 6 28) 4,scalar (.or 5 5 6) 4,
    imm 29 29 8 2,imm 30 30 8 2,imm 7 7 (-1#64) 2,scalar (.branch .ne 7 0 (-22#64)) 4]

theorem exact_compare_sites :
    checkFragment riscvInstructions 150 (aesOps (compareSetup 192 288)) = true ∧
    checkFragment riscvInstructions 162 (aesOps compareCycle) = true ∧
    checkFragment riscvInstructions 188 (masked 20 ++ aesOps (compareSetup 384 480)) = true ∧
    checkFragment riscvInstructions 208 (aesOps compareCycle) = true ∧
    checkFragment riscvInstructions 234 (masked 21) = true := by decide +kernel

theorem exact_local_sites :
    checkFragment riscvInstructions 458 (aesOps (testSetup 9)) = true ∧
    checkFragment riscvInstructions 466 (aesOps BlsG2Double.RISCV64.testCycle) = true ∧
    checkFragment riscvInstructions 482 (masked 22 ++ aesOps (testSetup 18)) = true ∧
    checkFragment riscvInstructions 498 (aesOps BlsG2Double.RISCV64.testCycle) = true ∧
    checkFragment riscvInstructions 514 (masked 23 ++ zeroSetup) = true ∧
    checkFragment riscvInstructions 536 (aesOps zeroCycle) = true ∧
    checkFragment riscvInstructions 548 (aesOps oneSetup) = true ∧
    checkFragment riscvInstructions 564 (aesOps oneCycle) = true ∧
    checkFragment riscvInstructions 578 (aesOps selectionSetup) = true ∧
    checkFragment riscvInstructions 596 (aesOps selectCycle) = true ∧
    checkFragment riscvInstructions 660 (aesOps release) = true := by decide +kernel

end Crypto.BlsG2Add.RISCV64
