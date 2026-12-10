import Models.BlsFp2SignBitStandardImage
import Proofs.BlsFpCanonical.RISCVCode

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.BlsFpCanonical.RISCV64 (saved)

def frame : List Op := scalar (.addi 2 2 (-128#64)) 2 ::
  saved.zipIdx.map (fun (r, i) => scalar (.store .double r 2 (BitVec.ofNat 64 (16 + 8 * i))) 2)

def beforeFirst : List Op := frame ++
  [scalar (.add 9 0 11) 2, scalar (.add 18 0 10) 2, scalar (.add 10 0 18) 2, scalar (.add 11 0 2) 2]

def firstCall : Op := .core (.core (.jal 1 (BitVec.ofInt 64 (riscvSignDelta - 36))))

def beforeSecond : List Op := [scalar (.addi 10 18 48) 4, scalar (.addi 11 2 8) 2]

def secondCall : Op := .core (.core (.jal 1 (BitVec.ofInt 64 (riscvSignDelta - 46))))

def prepareFold : List Op :=
  [scalar (.addi 29 18 48) 4, scalar (.addi 7 0 6) 2, scalar (.addi 5 0 0) 2]

def foldStep : List Op :=
  [scalar (.load .double 6 29 0) 4, scalar (.or 5 5 6) 4,
   scalar (.addi 29 29 8) 2, scalar (.addi 7 7 (-1#64)) 2, scalar (.branch .ne 7 0 (-12#64)) 4]

def selectSign : List Op :=
  [.sltu 5 0 5, scalar (.addi 5 5 (-1#64)) 2,
   scalar (.load .double 6 2 0) 2, scalar (.load .double 7 2 8) 2,
   scalar (.xor 6 6 7) 4, scalar (.and 6 6 5) 4, scalar (.xor 7 7 6) 4,
   scalar (.store .double 7 9 0) 4]

def restore : List Op :=
  [scalar (.addi 10 0 0) 2] ++ saved.zipIdx.map (fun (r, i) => scalar (.load .double r 2 (BitVec.ofNat 64 (16 + 8 * i))) 2) ++
    [scalar (.addi 2 2 128) 2, scalar .ret 2]

def program : List Op :=
  beforeFirst ++ [firstCall] ++ beforeSecond ++ [secondCall] ++ prepareFold ++ foldStep ++ selectSign ++ restore

set_option maxRecDepth 12000 in
theorem exact_program :
    (riscvInstructions.take (riscvInstructions.length - 3)).mapM decodeChunk = some program := by
  decide +kernel

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
