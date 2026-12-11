import Models.X25519CswapImage
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.X25519Cswap.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.Poly1305.RISCV64 (scalar Op decodeChunk execute checkFragment)
open Crypto.Keccak256 (byteLength decodeSequence)

def word (op : Crypto.RISCV64.Op) : Op := scalar op 4

def swapWord (offset : Addr) : List Op :=
  [word (.load .double 5 10 offset), word (.load .double 6 11 offset),
   word (.xor 7 5 6), word (.and 7 7 12), word (.xor 5 5 7), word (.xor 6 6 7),
   word (.store .double 5 10 offset), word (.store .double 6 11 offset)]

def statusOp : Op := scalar (.addi 10 0 0) 2

def returnCode : List Op := [statusOp, scalar .ret 2]

def code : List Op :=
  [0#64, 8#64, 16#64, 24#64].flatMap swapWord ++ returnCode

def decoded := decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions

theorem image_decodes : instructions.mapM decodeChunk = some code := by
  decide +kernel

theorem image_checked : checkFragment instructions 0 code = true := by decide +kernel

theorem image_length : byteLength instructions = 132 := by decide +kernel

end Crypto.X25519Cswap.RISCV64
