import Models.BlsG1AddStandardImage
import Proofs.BlsG1Add.StandardPlan
import Proofs.BlsG1Add.RISCVCode

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.BlsG1Add.RISCV64 (capture address linkedCall resultCopySetup resultCopyLoop release)
open Crypto.Poly1305.RISCV64 (Op decodeChunk scalar)

def arguments (stage : Stage) : List Op :=
  [address 10 stage.left, address 11 stage.right, address 12 (.temporary stage.output)]

def delta : Operation → Int
  | .add => StandardImage.riscvAddDelta
  | .sub => StandardImage.riscvSubDelta
  | .mul => StandardImage.riscvMulDelta

def operations : List Op :=
  (List.zipWith (fun stage off => arguments stage ++ [linkedCall (delta stage.operation) off])
    Standard.stages StandardImage.riscvCalls).flatten

def doubleArgs : List Op := [scalar (.add 10 0 9) 2, address 11 (.temporary 6)]
def selectArgs : List Op := [scalar (.add 10 0 9) 2, scalar (.add 11 0 18) 2, scalar (.add 12 0 2) 2]
def code : List Op :=
  capture ++ operations ++ doubleArgs ++ [linkedCall StandardImage.riscvDoubleDelta (StandardImage.riscvCalls[29]!)] ++
    selectArgs ++ [linkedCall StandardImage.riscvSelectDelta (StandardImage.riscvCalls[30]!)] ++
    resultCopySetup ++ resultCopyLoop ++ release

theorem exact_code : StandardImage.riscvInstructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsG1Add.Standard.RISCV64
