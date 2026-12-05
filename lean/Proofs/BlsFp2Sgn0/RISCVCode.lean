import Models.BlsFp2Sgn0Image
import Proofs.BlsFpCanonical.RISCVCode
import Proofs.AES128CTR.RISCV64Code

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.BlsFpCanonical.RISCV64 (prologue epilogue)

def scalar (op : Crypto.RISCV64.Op) (len : Nat) : Op := .core (Crypto.X25519.Add.RISCV64.scalar op len)

def beforeFirst : List Op := prologue.map Op.core ++
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2, scalar (.add 10 0 2) 2, scalar (.add 11 0 18) 2]

def firstCall : Op := .core (.core (.core (.jal 1 (BitVec.ofInt 64 (riscvCanonicalDelta - 36)))))
def secondCall : Op := .core (.core (.core (.jal 1 (BitVec.ofInt 64 (riscvCanonicalDelta - 78)))))

def beforeFold : List Op :=
  [scalar (.load .double 19 2 0) 2, scalar (.andi 19 19 1) 4, scalar (.add 29 0 2) 2,
   scalar (.addi 7 0 6) 2, scalar (.addi 5 0 0) 2]

def foldStep : List Op :=
  [scalar (.load .double 6 29 0) 4, scalar (.or 5 5 6) 4, scalar (.addi 29 29 8) 2,
   scalar (.addi 7 7 (-1#64)) 2, scalar (.branch .ne 7 0 (-12#64)) 4]

def beforeSecond : List Op := [.setIfZero 20 5, scalar (.add 10 0 2) 2, scalar (.addi 11 18 48) 4]

def emit : List Op :=
  [scalar (.load .double 5 2 0) 2, scalar (.and 5 5 20) 4,
   scalar (.or 5 5 19) 4, scalar (.store .double 5 9 0) 4]

def program := beforeFirst ++ [firstCall] ++ beforeFold ++ foldStep ++ beforeSecond ++ [secondCall] ++ emit ++ epilogue.map Op.core

set_option maxRecDepth 13000 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.BlsFp2Sgn0.RISCV64
