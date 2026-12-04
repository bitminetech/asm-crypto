import Models.BlsFpSubImage
import Proofs.X25519Add.RISCV64Program

namespace Crypto.BlsFpSub.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)

def difference : List Op :=
  [scalar (.addi 7 0 0) 2,
   scalar (.load .double 13 11 0) 2,
   scalar (.load .double 6 12 0) 4,
   .sltu 28 13 6,
   .core (.core (.sub 13 13 6)),
   .sltu 30 13 7,
   .core (.core (.sub 13 13 7)),
   scalar (.or 7 28 30) 4,
   scalar (.load .double 14 11 8) 2,
   scalar (.load .double 6 12 8) 4,
   .sltu 28 14 6,
   .core (.core (.sub 14 14 6)),
   .sltu 30 14 7,
   .core (.core (.sub 14 14 7)),
   scalar (.or 7 28 30) 4,
   scalar (.load .double 15 11 16) 2,
   scalar (.load .double 6 12 16) 4,
   .sltu 28 15 6,
   .core (.core (.sub 15 15 6)),
   .sltu 30 15 7,
   .core (.core (.sub 15 15 7)),
   scalar (.or 7 28 30) 4,
   scalar (.load .double 16 11 24) 4,
   scalar (.load .double 6 12 24) 4,
   .sltu 28 16 6,
   .core (.core (.sub 16 16 6)),
   .sltu 30 16 7,
   .core (.core (.sub 16 16 7)),
   scalar (.or 7 28 30) 4,
   scalar (.load .double 17 11 32) 4,
   scalar (.load .double 6 12 32) 4,
   .sltu 28 17 6,
   .core (.core (.sub 17 17 6)),
   .sltu 30 17 7,
   .core (.core (.sub 17 17 7)),
   scalar (.or 7 28 30) 4,
   scalar (.load .double 5 11 40) 4,
   scalar (.load .double 6 12 40) 4,
   .sltu 28 5 6,
   .core (.core (.sub 5 5 6)),
   .sltu 30 5 7,
   .core (.core (.sub 5 5 7)),
   scalar (.or 7 28 30) 4]

def locate : List Op :=
  [.core (.core (.sub 7 0 7)),
   scalar (.auipc 11 45056) 4,
   scalar (.addi 11 11 (-1936)) 4,
   scalar (.addi 29 0 0) 2]

def correction : List Op :=
  [scalar (.load .double 6 11 0) 4,
   scalar (.and 6 6 7) 4,
   scalar (.add 13 13 6) 2,
   .sltu 28 13 6,
   scalar (.add 13 13 29) 2,
   .sltu 29 13 29,
   scalar (.or 29 29 28) 4,
   scalar (.load .double 6 11 8) 4,
   scalar (.and 6 6 7) 4,
   scalar (.add 14 14 6) 2,
   .sltu 28 14 6,
   scalar (.add 14 14 29) 2,
   .sltu 29 14 29,
   scalar (.or 29 29 28) 4,
   scalar (.load .double 6 11 16) 4,
   scalar (.and 6 6 7) 4,
   scalar (.add 15 15 6) 2,
   .sltu 28 15 6,
   scalar (.add 15 15 29) 2,
   .sltu 29 15 29,
   scalar (.or 29 29 28) 4,
   scalar (.load .double 6 11 24) 4,
   scalar (.and 6 6 7) 4,
   scalar (.add 16 16 6) 2,
   .sltu 28 16 6,
   scalar (.add 16 16 29) 2,
   .sltu 29 16 29,
   scalar (.or 29 29 28) 4,
   scalar (.load .double 6 11 32) 4,
   scalar (.and 6 6 7) 4,
   scalar (.add 17 17 6) 2,
   .sltu 28 17 6,
   scalar (.add 17 17 29) 2,
   .sltu 29 17 29,
   scalar (.or 29 29 28) 4,
   scalar (.load .double 6 11 40) 4,
   scalar (.and 6 6 7) 4,
   scalar (.add 5 5 6) 2,
   .sltu 28 5 6,
   scalar (.add 5 5 29) 2,
   .sltu 29 5 29,
   scalar (.or 29 29 28) 4]

def stores : List Op :=
  [scalar (.store .double 13 10 0) 2,
   scalar (.store .double 14 10 8) 2,
   scalar (.store .double 15 10 16) 2,
   scalar (.store .double 16 10 24) 4,
   scalar (.store .double 17 10 32) 4,
   scalar (.store .double 5 10 40) 4,
   scalar .ret 2]

def program : List Op := difference ++ locate ++ correction ++ stores

set_option maxRecDepth 8192 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.BlsFpSub.RISCV64
