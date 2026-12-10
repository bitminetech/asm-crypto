import Models.BlsG1AddStandardImage
import Proofs.BlsG1Add.StandardPlan
import Proofs.BlsG1Add.X86Code

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.Standard.X86_64

open X86 Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.BlsG1Add.X86_64 (capture address linkedCall resultCopy release)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsG1Double.X86_64 (decodeChunk)
open Crypto.BlsG1Add.StandardImage

def arguments (stage : Stage) : List Instr :=
  [address .rdi stage.left, address .rsi stage.right, address .rdx (.temporary stage.output)]

def delta : Operation → Int
  | .add => StandardImage.x86AddDelta
  | .sub => StandardImage.x86SubDelta
  | .mul => StandardImage.x86MulDelta

def adxDelta : Operation → Int
  | .add => x86ADXAddDelta
  | .sub => x86ADXSubDelta
  | .mul => x86ADXMulDelta

def operations (sites : List Nat) (target : Operation → Int) : List Instr :=
  (List.zipWith (fun stage off => arguments stage ++ [linkedCall (target stage.operation) off])
    Standard.stages sites).flatten

def doubleArgs : List Instr := [move .rdi .rbx, address .rsi (.temporary 6)]
def selectArgs : List Instr := [move .rdi .rbx, move .rsi .rbp, move .rdx .rsp]

def code (sites : List Nat) (target : Operation → Int) (double select : Int) : List Instr :=
  capture ++ operations sites target ++ doubleArgs ++ [linkedCall double (sites[29]!)] ++
    selectArgs ++ [linkedCall select (sites[30]!)] ++ resultCopy ++ release

theorem exact_code : StandardImage.x86Instructions.mapM decodeChunk =
    some (code StandardImage.x86Calls delta StandardImage.x86DoubleDelta StandardImage.x86SelectDelta) := by decide +kernel

theorem adx_exact_code : x86ADXInstructions.mapM decodeChunk =
    some (code x86ADXCalls adxDelta x86ADXDoubleDelta x86ADXSelectDelta) := by decide +kernel

end Crypto.BlsG1Add.Standard.X86_64
