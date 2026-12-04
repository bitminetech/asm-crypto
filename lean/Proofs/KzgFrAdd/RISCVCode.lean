import Models.KzgFrAddImage
import Proofs.ModularAdd.RISCVCode

namespace Crypto.Kzg.FrAdd.RISCV64

open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.P256.ModAdd.RISCV64 (scalar)

def sumCode : List Op :=
  [scalar (.addi 7 0 0) 2,
   scalar (.load .double 13 11 0) 2,
   scalar (.load .double 6 12 0) 4,
   scalar (.add 13 13 6) 2,
   .core (.sltu 28 13 6),
   scalar (.add 13 13 7) 2,
   .core (.sltu 7 13 7),
   scalar (.or 7 7 28) 4,
   scalar (.load .double 14 11 8) 2,
   scalar (.load .double 6 12 8) 4,
   scalar (.add 14 14 6) 2,
   .core (.sltu 28 14 6),
   scalar (.add 14 14 7) 2,
   .core (.sltu 7 14 7),
   scalar (.or 7 7 28) 4,
   scalar (.load .double 15 11 16) 2,
   scalar (.load .double 6 12 16) 4,
   scalar (.add 15 15 6) 2,
   .core (.sltu 28 15 6),
   scalar (.add 15 15 7) 2,
   .core (.sltu 7 15 7),
   scalar (.or 7 7 28) 4,
   scalar (.load .double 16 11 24) 4,
   scalar (.load .double 6 12 24) 4,
   scalar (.add 16 16 6) 2,
   .core (.sltu 28 16 6),
   scalar (.add 16 16 7) 2,
   .core (.sltu 7 16 7),
   scalar (.or 7 7 28) 4]

def locate : List Op :=
  [scalar (.auipc 11 16384) 4,
   scalar (.addi 11 11 1724) 4]

def measureBorrow : List Op :=
  [scalar (.addi 29 0 0) 2,
   scalar (.load .double 6 11 0) 4,
   .core (.sltu 28 13 6),
   .core (.core (.core (.sub 30 13 6))),
   .core (.sltu 30 30 29),
   scalar (.or 29 28 30) 4,
   scalar (.load .double 6 11 8) 4,
   .core (.sltu 28 14 6),
   .core (.core (.core (.sub 30 14 6))),
   .core (.sltu 30 30 29),
   scalar (.or 29 28 30) 4,
   scalar (.load .double 6 11 16) 4,
   .core (.sltu 28 15 6),
   .core (.core (.core (.sub 30 15 6))),
   .core (.sltu 30 30 29),
   scalar (.or 29 28 30) 4,
   scalar (.load .double 6 11 24) 4,
   .core (.sltu 28 16 6),
   .core (.core (.core (.sub 30 16 6))),
   .core (.sltu 30 30 29),
   scalar (.or 29 28 30) 4]

def selectMask : List Op :=
  [.xorImmediate 29 29 1,
   scalar (.or 7 7 29) 4,
   .core (.core (.core (.sub 7 0 7))),
   scalar (.addi 29 0 0) 2]

def subtractMasked : List Op :=
  [scalar (.load .double 6 11 0) 4,
   scalar (.and 6 6 7) 4,
   .core (.sltu 28 13 6),
   .core (.core (.core (.sub 13 13 6))),
   .core (.sltu 30 13 29),
   .core (.core (.core (.sub 13 13 29))),
   scalar (.or 29 28 30) 4,
   scalar (.load .double 6 11 8) 4,
   scalar (.and 6 6 7) 4,
   .core (.sltu 28 14 6),
   .core (.core (.core (.sub 14 14 6))),
   .core (.sltu 30 14 29),
   .core (.core (.core (.sub 14 14 29))),
   scalar (.or 29 28 30) 4,
   scalar (.load .double 6 11 16) 4,
   scalar (.and 6 6 7) 4,
   .core (.sltu 28 15 6),
   .core (.core (.core (.sub 15 15 6))),
   .core (.sltu 30 15 29),
   .core (.core (.core (.sub 15 15 29))),
   scalar (.or 29 28 30) 4,
   scalar (.load .double 6 11 24) 4,
   scalar (.and 6 6 7) 4,
   .core (.sltu 28 16 6),
   .core (.core (.core (.sub 16 16 6))),
   .core (.sltu 30 16 29),
   .core (.core (.core (.sub 16 16 29))),
   scalar (.or 29 28 30) 4]

def stores : List Op :=
  [scalar (.store .double 13 10 0) 2,
   scalar (.store .double 14 10 8) 2,
   scalar (.store .double 15 10 16) 2,
   scalar (.store .double 16 10 24) 4,
   scalar .ret 2]

def program : List Op := sumCode ++ locate ++ measureBorrow ++ selectMask ++ subtractMasked ++ stores

set_option maxRecDepth 8192 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.Kzg.FrAdd.RISCV64
