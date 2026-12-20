import Models.BlsFp2NegLegacyImage
import Proofs.BlsFp12Conjugate.RISCVCode

namespace Crypto.BlsFp2NegLegacy.RISCV64

open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk flow)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop)

def enter : List Op :=
  (callerEnter 48 ++ [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2]).map .core

def prepare (upper : Bool) : List Op :=
  let src := if upper then scalar (.addi 29 18 48) 4 else scalar (.add 29 0 18) 2
  let dst := if upper then scalar (.addi 11 9 48) 4 else scalar (.add 11 0 9) 2
  [src, scalar (.add 30 0 2) 2, scalar (.addi 7 0 6) 2].map .core ++ copyLoop ++
    [scalar (.add 10 0 2) 2, dst].map .core

def call (site : Int) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvReferenceDelta - site)))))

def code : List Op :=
  enter ++ prepare false ++ [call 60] ++ prepare true ++ [call 96] ++ (callerLeave 48).map .core

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

theorem exact_calls :
    checkedRoutine decodeChunk Op.width flow 0 riscvInstructions
      [(60, riscvReferenceDelta), (96, riscvReferenceDelta)] 128 = true := by decide +kernel

#print axioms exact_code
#print axioms exact_calls

end Crypto.BlsFp2NegLegacy.RISCV64
