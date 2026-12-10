import Models.Ed25519SubImage
import Proofs.Curve25519Sub.RISCV64Program

namespace Crypto.Ed25519.Sub.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar mask)
open Crypto.Curve25519Sub.RISCV64 (sub fold)

def loads : List Op :=
  [scalar (.load .double 13 10 0) 2,
   scalar (.load .double 14 10 8) 2,
   scalar (.load .double 15 10 16) 2,
   scalar (.load .double 16 10 24) 4,
   scalar (.addi 29 0 0) 2]

def first : List Op :=
  [scalar (.load .double 10 11 0) 2,
   .sltu 7 13 10,
   .core (.core (.sub 13 13 10 true)),
   .sltu 10 13 29,
   sub 13 13 29,
   scalar (.or 29 10 7) 4]

def differenceWord (d : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 5 11 off) 4,
   .sltu 7 d 5, sub d d 5, .sltu 5 d 29, sub d d 29, scalar (.or 29 5 7) 4]

def difference : List Op := first ++ differenceWord 14 8 ++ differenceWord 15 16 ++ differenceWord 16 24

def stores : List Op :=
  [scalar (.store .double 13 12 0) 2,
   scalar (.store .double 14 12 8) 2,
   scalar (.store .double 15 12 16) 2,
   scalar (.store .double 16 12 24) 4]

def program : List Op := loads ++ difference ++ fold ++ fold ++ stores ++ [scalar (.addi 10 0 0) 2, scalar .ret 2]

set_option maxRecDepth 8192 in
theorem exact_program : instructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.Ed25519.Sub.RISCV64
