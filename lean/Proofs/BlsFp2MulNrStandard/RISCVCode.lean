import Models.BlsFp2MulNrStandardImage
import Proofs.BlsFp2Add.RISCVCode
import Proofs.BlsFpSub.RISCVStandardCode

namespace Crypto.BlsFp2MulNrStandard.RISCV64

open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk flow)
open Crypto.Poly1305.RISCV64 (scalar)
def keepPointers :=
  [scalar (.add 9 0 10) 2, scalar (.add 19 0 11) 2, scalar (.addi 18 10 48) 4,
   scalar (.add 11 0 18) 2, scalar (.add 12 0 19) 2]

def args :=
  [scalar (.add 10 0 9) 2, scalar (.add 11 0 18) 2, scalar (.addi 12 19 48) 4]

def enter : List Op :=
  ([scalar (.addi 2 2 (-32)) 2,
    scalar (.store .double 1 2 0) 2,
    scalar (.store .double 9 2 8) 2,
    scalar (.store .double 18 2 16) 2,
    scalar (.store .double 19 2 24) 2] ++ keepPointers).map .core

def leave : List Op :=
  [scalar (.load .double 19 2 24) 2,
   scalar (.load .double 18 2 16) 2,
   scalar (.load .double 9 2 8) 2,
   scalar (.load .double 1 2 0) 2,
   scalar (.addi 2 2 32) 2, scalar .ret 2].map .core

def scalarDelta (hi : Bool) := if hi then Image.riscvAddDelta else Image.riscvSubDelta

def branch (hi : Bool) (off : Nat) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (scalarDelta hi - off)))))

def code : List Op :=
  enter ++ [branch false 22] ++ args.map .core ++ [branch true 34] ++ leave

theorem exact_code : Image.riscvInstructions.mapM decodeChunk = some code := by
  decide +kernel

end Crypto.BlsFp2MulNrStandard.RISCV64
