import Models.KzgFrFromU64Image
import Proofs.X25519Add.RISCV64Program

namespace Crypto.Kzg.FrFromU64.RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)

def saved : List Reg := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def prologue : List Op :=
  scalar (.addi 2 2 (-144#64)) 2 ::
    saved.zipIdx.map (fun (r, i) => scalar (.store .double r 2 (BitVec.ofNat 64 (32 + 8 * i))) 2)

def epilogue : List Op :=
  saved.zipIdx.map (fun (r, i) => scalar (.load .double r 2 (BitVec.ofNat 64 (32 + 8 * i))) 2) ++
    [scalar (.addi 2 2 144) 2, scalar .ret 2]

def loadInput : Op := scalar (.load .double 5 10 0) 4
def zeroStatus : Op := scalar (.addi 10 0 0) 2

def prepareOperands : List Op :=
  [loadInput, scalar (.store .double 5 2 0) 2,
   scalar (.store .double 0 2 8) 2,
   scalar (.store .double 0 2 16) 2,
   scalar (.store .double 0 2 24) 2,
   scalar (.add 12 0 11) 2,
   scalar (.add 10 0 2) 2,
   scalar (.auipc 11 16384) 4,
   scalar (.addi 11 11 (-108#64)) 4]

def beforeCall : List Op := prologue ++ prepareOperands
def call : Op := .core (.core (.jal 1 (BitVec.ofInt 64 (riscvFrMulDelta - riscvCallOffset))))
def afterCall : List Op := zeroStatus :: epilogue
def program : List Op := beforeCall ++ [call] ++ afterCall

theorem call_offset : (beforeCall.map Op.width).sum = riscvCallOffset := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by
  decide +kernel

end Crypto.Kzg.FrFromU64.RISCV64
