import Proofs.BlsFp2Square.CallSites
import Proofs.BlsFp12Conjugate.ARMCode

namespace Crypto.BlsFp2Square.ARM64

open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)

def capture : List Arm64.Instr := callerEnter 192 ++ [move .x19 .x0, move .x20 .x1]

def addressBase : Slot → Arm64.Reg
  | .input _ => .x20
  | .temporary _ => .sp
  | .result _ => .x19

def offset : Slot → Nat
  | .input n | .temporary n | .result n => n

def arguments (site : Site) : List Arm64.Instr :=
  let a := site.arguments
  [addImm .x0 (addressBase a.result) (offset a.result),
   addImm .x1 (addressBase a.left) (offset a.left),
   addImm .x2 (addressBase a.right) (offset a.right)]

def call (site : Site) : Arm64.Instr := .bl (BitVec.ofInt 64 (site.op.armDelta - site.armOffset))

def code : List Arm64.Instr :=
  capture ++ (sites.map (fun site => arguments site ++ [call site])).flatten ++ callerLeave 192

theorem exact_code :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp2Square.ARM64
