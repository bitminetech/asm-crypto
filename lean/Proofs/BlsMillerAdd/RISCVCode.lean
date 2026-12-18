import Proofs.BlsMillerAdd.RISCVPrepare

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12800000
namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.BlsMillerAdd.Image
open Crypto.Poly1305.RISCV64 (Op scalar)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def operations : List Op := lineSites.flatMap fun (s, site) => arguments s ++ [call s site]

def copyQ : List Op := [ptr 10 21 0, ptr 11 19 0, scalar (.addi 12 0 24) 2]

def copyCycle : List Op :=
  [scalar (.load .double 13 11 0) 2, scalar (.store .double 13 10 0) 2,
   scalar (.addi 11 11 8) 2, scalar (.addi 10 10 8) 2,
   scalar (.addi 12 12 (-1#64)) 2, scalar (.branch .ne 12 0 (-10#64)) 2]

def oneSetup : List Op :=
  let disp := riscvOneDelta - 56 - 234
  let high := (disp + 2048) / 4096 * 4096
  [scalar (.auipc 11 (BitVec.ofInt 64 high)) 4,
   scalar (.addi 11 11 (BitVec.ofInt 64 (disp - high))) 4, scalar (.addi 11 11 56) 4,
   scalar (.addi 12 0 6) 2]

def oneCycle : List Op :=
  [scalar (.load .double 13 11 0) 2, scalar (.store .double 13 10 0) 2,
   scalar (.store .double 0 10 48) 4, scalar (.addi 11 11 8) 2, scalar (.addi 10 10 8) 2,
   scalar (.addi 12 12 (-1#64)) 2, scalar (.branch .ne 12 0 (-14#64)) 2]

def copyT : List Op := [ptr 10 10 48, ptr 11 18 0, scalar (.addi 12 0 36) 4]

def sumArgs : List Op := [ptr 10 21 288, ptr 11 21 0, ptr 12 18 0]
def sumCall : Op := .core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvG2AddDelta - 294))))
def release : List Op :=
  [scalar (.addi 10 0 0) 2, scalar (.load .double 1 2 672) 4, scalar (.load .double 9 2 680) 4,
   scalar (.load .double 18 2 688) 4, scalar (.load .double 19 2 696) 4,
   scalar (.load .double 20 2 704) 4, scalar (.load .double 21 2 712) 4,
   scalar (.addi 2 2 720) 4, scalar .ret 2]

def code := capture ++ operations ++ copyQ ++ copyCycle ++ oneSetup ++ oneCycle ++
  copyT ++ copyCycle ++ sumArgs ++ [sumCall] ++ release

theorem exact_code :
    (riscvInstructions.take code.length).mapM Crypto.AES128CTR.RISCV64.decodeChunk = some (code.map .core) := by
  decide +kernel

theorem exact_fragments :
    checkFragment riscvInstructions 216 (copyQ.map .core) = true ∧
    checkFragment riscvInstructions 222 (copyCycle.map .core) = true ∧
    checkFragment riscvInstructions 234 (oneSetup.map .core) = true ∧
    checkFragment riscvInstructions 248 (oneCycle.map .core) = true ∧
    checkFragment riscvInstructions 264 (copyT.map .core) = true ∧
    checkFragment riscvInstructions 274 (copyCycle.map .core) = true ∧
    checkFragment riscvInstructions 286 ((sumArgs ++ [sumCall]).map .core) = true ∧
    checkFragment riscvInstructions 298 (release.map .core) = true := by decide +kernel

#print axioms exact_code
#print axioms exact_fragments

end Crypto.BlsMillerAdd.RISCV64
