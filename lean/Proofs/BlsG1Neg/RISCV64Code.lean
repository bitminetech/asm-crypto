import Models.BlsG1NegImage
import Proofs.X25519Add.RISCV64Program

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)

def saved : List Reg := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def prologue : List Op :=
  scalar (.addi 2 2 (-112#64)) 2 ::
    (saved.zipIdx).map (fun (r, i) => scalar (.store .double r 2 (BitVec.ofNat 64 (8 * i))) 2)

def epilogue : List Op :=
  (saved.zipIdx).map (fun (r, i) => scalar (.load .double r 2 (BitVec.ofNat 64 (8 * i))) 2) ++
    [scalar (.addi 2 2 112) 2, scalar .ret 2]

def copyWord : List Op :=
  [scalar (.load .double 28 29 0) 4, scalar (.store .double 28 30 0) 4,
   scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2,
   scalar (.addi 7 7 (-1#64)) 2, scalar (.branch .ne 7 0 (-14#64)) 4]

def copyCoordinate (start : List Op) : List Op := start ++ [scalar (.addi 7 0 6) 2] ++ copyWord

def entry : List Op := prologue ++ [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2]
def copyX : List Op := copyCoordinate [scalar (.add 29 0 9) 2, scalar (.add 30 0 18) 2]
def copyZ : List Op := copyCoordinate [scalar (.addi 29 9 96) 4, scalar (.addi 30 18 96) 4]
def arguments : List Op := [scalar (.addi 10 18 48) 4, scalar (.addi 11 9 48) 4]

def call : Op := .core (.core (.jal 1 (BitVec.ofInt 64 (riscvFpNegDelta - riscvCallOffset))))
def beforeCall : List Op := entry ++ copyX ++ copyZ ++ arguments
def afterCall : List Op := scalar (.addi 10 0 0) 2 :: epilogue
def program : List Op := beforeCall ++ [call] ++ afterCall

theorem call_offset : (beforeCall.map Op.width).sum = riscvCallOffset := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.BlsG1Neg.RISCV64
