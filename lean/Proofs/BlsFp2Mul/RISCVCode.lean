import Models.BlsFp2MulImage
import Proofs.BlsFp12Conjugate.RISCVCode

namespace Crypto.BlsFp2Mul.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop)

def move (dst src : Reg) : Op := .core (scalar (.add dst 0 src) 2)
def address (dst src : Reg) (displacement : Addr) (width : Nat) : Op :=
  .core (scalar (.addi dst src displacement) width)
def call (target : Int) (offset : Nat) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (target - offset)))))

def savePointers : List Op :=
  (callerEnter 192).map .core ++ [move 9 10, move 18 11, move 19 12]

def firstMulArgs : List Op := [move 10 2, move 11 18, move 12 19]
def secondMulArgs : List Op := [address 10 2 48 2, address 11 18 48 4, address 12 19 48 4]
def leftAddArgs : List Op := [address 10 2 96 2, move 11 18, address 12 18 48 4]
def rightAddArgs : List Op := [address 10 2 144 2, move 11 19, address 12 19 48 4]
def crossMulArgs : List Op := [address 10 2 96 2, address 11 2 96 2, address 12 2 144 2]
def crossSub0Args : List Op := [address 10 2 96 2, address 11 2 96 2, move 12 2]
def crossSub1Args : List Op := [address 10 2 96 2, address 11 2 96 2, address 12 2 48 2]
def realSubArgs : List Op := [move 10 9, move 11 2, address 12 2 48 2]

def outputCopy : List Op := [address 29 2 96 4, address 30 9 48 4, address 7 0 6 2] ++ copyLoop

def code : List Op :=
  savePointers ++ firstMulArgs ++ [call riscvMulDelta 40] ++ secondMulArgs ++ [call riscvMulDelta 54] ++
  leftAddArgs ++ [call riscvAddDelta 66] ++ rightAddArgs ++ [call riscvAddDelta 78] ++
  crossMulArgs ++ [call riscvMulDelta 88] ++ crossSub0Args ++ [call riscvSubDelta 98] ++
  crossSub1Args ++ [call riscvSubDelta 108] ++ realSubArgs ++ [call riscvSubDelta 118] ++
  outputCopy ++ (callerLeave 192).map .core

set_option maxRecDepth 13000 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsFp2Mul.RISCV64
