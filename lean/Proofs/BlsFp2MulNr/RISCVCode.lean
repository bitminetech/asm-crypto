import Models.BlsFp2MulNrImage
import Proofs.BlsFp12Conjugate.RISCVCode

namespace Crypto.BlsFp2MulNr.RISCV64

open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop)

def beforeSub : List Op := (callerEnter 48 ++
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2,
   scalar (.add 10 0 2) 2, scalar (.add 11 0 18) 2, scalar (.addi 12 18 48) 4]).map .core

def subtractCall : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvSubDelta - riscvSubCallOffset)))))

def beforeAdd : List Op :=
  [scalar (.addi 10 9 48) 4, scalar (.add 11 0 18) 2, scalar (.addi 12 18 48) 4].map .core

def additionCall : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvAddDelta - riscvAddCallOffset)))))

def copyStart : List Op :=
  [scalar (.add 29 0 2) 2, scalar (.add 30 0 9) 2, scalar (.addi 7 0 6) 2].map .core

def code : List Op :=
  beforeSub ++ [subtractCall] ++ beforeAdd ++ [additionCall] ++ copyStart ++ copyLoop ++ (callerLeave 48).map .core

theorem exact_code :
    riscvInstructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsFp2MulNr.RISCV64
