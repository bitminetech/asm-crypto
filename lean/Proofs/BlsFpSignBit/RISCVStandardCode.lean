import Models.BlsFpSignBitStandardImage
import Proofs.BlsFpCanonical.RISCVStandardCode

namespace Crypto.BlsFpSignBit.RISCV64.StandardCall

open Crypto.RISCV64 (Reg)
open Crypto.BlsFpSignBit.Standard
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)

def beforeCall : List Op := Crypto.BlsFpCanonical.RISCV64.StandardCall.prologue ++
  [scalar (.add 9 0 11) 2, scalar (.add 11 0 2) 2]

def call : Op := .core (.core (.jal 1 (BitVec.ofInt 64 (riscvCanonicalDelta - riscvCallOffset))))

def inputRegs : List Reg := [12, 13, 14, 15, 16, 17]
def differenceRegs : List Reg := [18, 19, 20, 21, 22, 23]
def loadInput : List Op :=
  inputRegs.zipIdx.map fun (r, i) => scalar (.load .double r 2 (BitVec.ofNat 64 (8 * i))) 2

def locateModulus : List Op :=
  [scalar (.auipc 29 (BitVec.ofInt 64 (((riscvModulusDelta - 48 + 2048) / 4096) * 4096))) 4,
   scalar (.addi 29 29 (BitVec.ofInt 64 ((riscvModulusDelta - 48) - (((riscvModulusDelta - 48 + 2048) / 4096) * 4096)))) 4]

def clearBorrow : Op := scalar (.addi 5 0 0) 2

def subtractLimb (result input : Reg) (i : Nat) : List Op :=
  [scalar (.load .double result 29 (BitVec.ofNat 64 (8 * i))) 4,
   .sltu 6 result input, .core (.core (.sub result result input)),
   .sltu 7 result 5, .core (.core (.sub result result 5)), scalar (.or 5 6 7) 4]

def compareLimb (result input : Reg) : List Op :=
  [.sltu 6 result input, .core (.core (.sub 7 result input)), .sltu 7 7 5, scalar (.or 5 6 7) 4]

def difference : List Op :=
  (differenceRegs.zip inputRegs).zipIdx.flatMap fun ((result, input), i) => subtractLimb result input i

def compare : List Op := (differenceRegs.zip inputRegs).flatMap fun (result, input) => compareLimb result input

def emit : Op := scalar (.store .double 5 9 0) 4
def body : List Op := loadInput ++ locateModulus ++ [clearBorrow] ++ difference ++ [clearBorrow] ++ compare ++ [emit]
def program : List Op := beforeCall ++ [call] ++ body ++ [scalar (.addi 10 0 0) 2] ++ Crypto.BlsFpCanonical.RISCV64.StandardCall.epilogue

set_option maxRecDepth 12000 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by
  decide +kernel

end Crypto.BlsFpSignBit.RISCV64.StandardCall
