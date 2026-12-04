import Models.Curve25519SubImage
import Proofs.X25519Add.RISCV64Program

namespace Crypto.Curve25519Sub.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar loads mask stores)

def sub (d a b : Reg) : Op := .core (.core (.sub d a b))

def differenceWord (d : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 5 12 off) 4,
   .sltu 7 d 5,
   sub d d 5,
   .sltu 5 d 29,
   sub d d 29,
   scalar (.or 29 5 7) 4]

def difference : List Op :=
  differenceWord 13 0 ++ differenceWord 14 8 ++ differenceWord 15 16 ++ differenceWord 16 24

def foldWord (d source target : Reg) : List Op :=
  [.sltu target d source, sub d d source]

def fold : List Op :=
  mask ++ foldWord 13 29 5 ++ foldWord 14 5 6 ++ foldWord 15 6 5 ++ foldWord 16 5 29

def program : List Op := loads ++ difference ++ fold ++ fold ++ stores ++ [scalar .ret 2]

set_option maxRecDepth 8192 in
theorem exact_program : instructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.Curve25519Sub.RISCV64
