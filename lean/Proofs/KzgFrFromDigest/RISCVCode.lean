import Models.KzgFrFromDigestImage
import Proofs.X25519Add.RISCV64Program

namespace Crypto.Kzg.FrFromDigest.RISCV64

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

def decodeWord (dest : Reg) (off : Nat) (sourceReg : Reg := 11) : List Op :=
  scalar (.load .byte dest sourceReg (BitVec.ofNat 64 off)) 4 ::
    (List.range 7).flatMap fun i =>
      [scalar (.slli dest dest 8) 2, scalar (.load .byte 31 sourceReg (BitVec.ofNat 64 (off + i + 1))) 4,
        scalar (.or dest dest 31) 4]

def inputLoads : List Op := ((decodeWord 12 24 10 ++ decodeWord 13 16 10) ++ decodeWord 14 8 10) ++ decodeWord 15 0 10

def setOperands : List Op :=
  [scalar (.store .double 12 2 0) 2,
   scalar (.store .double 13 2 8) 2,
   scalar (.store .double 14 2 16) 2,
   scalar (.store .double 15 2 24) 2,
   scalar (.add 12 0 11) 2,
   scalar (.add 10 0 2) 2,
   scalar (.auipc 11 16384) 4,
   scalar (.addi 11 11 (-16#64)) 4]

def prepareOperands : List Op := inputLoads ++ setOperands

def beforeCall : List Op := prologue ++ prepareOperands
def call : Op := .core (.core (.jal 1 (BitVec.ofInt 64 (riscvFrMulDelta - riscvCallOffset))))
def afterCall : List Op := epilogue
def program : List Op := beforeCall ++ [call] ++ afterCall

theorem call_offset : (beforeCall.map Op.width).sum = riscvCallOffset := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by
  decide +kernel

end Crypto.Kzg.FrFromDigest.RISCV64
