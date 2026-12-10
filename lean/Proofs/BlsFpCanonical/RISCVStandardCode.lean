import Models.BlsFpCanonicalStandardImage
import Proofs.X25519Add.RISCV64Program

namespace Crypto.BlsFpCanonical.RISCV64.StandardCall

open Crypto.RISCV64 (Reg)
open Crypto.BlsFpCanonical.Standard
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)

def saved : List Reg := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def prologue : List Op :=
  scalar (.addi 2 2 (-160#64)) 2 ::
    saved.zipIdx.map (fun (r, i) => scalar (.store .double r 2 (BitVec.ofNat 64 (48 + 8 * i))) 2)

def epilogue : List Op :=
  saved.zipIdx.map (fun (r, i) => scalar (.load .double r 2 (BitVec.ofNat 64 (48 + 8 * i))) 2) ++
    [scalar (.addi 2 2 160) 2, scalar .ret 2]

def placeOne : List Op :=
  [scalar (.addi 5 0 1) 2,
   scalar (.store .double 5 2 0) 2,
   scalar (.store .double 0 2 8) 2,
   scalar (.store .double 0 2 16) 2,
   scalar (.store .double 0 2 24) 2,
   scalar (.store .double 0 2 32) 2,
   scalar (.store .double 0 2 40) 2,
   scalar (.add 12 0 11) 2,
   scalar (.add 11 0 2) 2]

def beforeCall : List Op := prologue ++ placeOne
def call : Op := .core (.core (.jal 1 (BitVec.ofInt 64 (riscvMulDelta - riscvCallOffset))))
def afterCall : List Op := epilogue
def program : List Op := beforeCall ++ [call] ++ afterCall

theorem call_offset : (beforeCall.map Op.width).sum = riscvCallOffset := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by
  decide +kernel

end Crypto.BlsFpCanonical.RISCV64.StandardCall
