import Models.Ed25519AddImage
import Proofs.Poly1305.RISCV64Replay

namespace Crypto.Ed25519.Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)

def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (.core (.scalar ⟨op, width⟩))

def loads : List Op :=
  [scalar (.load .double 13 10 0) 2,
   scalar (.load .double 14 10 8) 2,
   scalar (.load .double 15 10 16) 2,
   scalar (.load .double 16 10 24) 4,
   scalar (.addi 29 0 0) 2]

def sumWord (d : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 5 11 off) 4,
   scalar (.add d d 5) 2,
   .sltu 7 d 5,
   scalar (.add d d 29) 2,
   .sltu 29 d 29,
   scalar (.or 29 29 7) 4]

def sum : List Op :=
  sumWord 13 0 ++ sumWord 14 8 ++ sumWord 15 16 ++ sumWord 16 24

def mask : List Op :=
  [.core (.core (.sub 29 0 29)), scalar (.andi 29 29 38) 4]

def foldWord (d : Reg) : List Op :=
  [scalar (.add d d 29) 2, .sltu 29 d 29]

def fold : List Op :=
  mask ++ foldWord 13 ++ foldWord 14 ++ foldWord 15 ++ foldWord 16

def stores : List Op :=
  [scalar (.store .double 13 12 0) 2,
   scalar (.store .double 14 12 8) 2,
   scalar (.store .double 15 12 16) 2,
   scalar (.store .double 16 12 24) 4]

def finalFold : List Op := mask ++ foldWord 13 ++ foldWord 14 ++ foldWord 15 ++ [scalar (.add 16 16 29) 2]

def program : List Op := loads ++ sum ++ fold ++ finalFold ++ stores ++ [scalar (.addi 10 0 0) 4, scalar .ret 2]

set_option maxRecDepth 8192 in
theorem exact_program : instructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.Ed25519.Add.RISCV64
