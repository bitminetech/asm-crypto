import Proofs.BlsFp2MulFp.CallSites
import Proofs.BlsFp12Conjugate.ARMCode

namespace Crypto.BlsFp2MulFp.ARM64

open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def capture : List Arm64.Instr := saveCode 96#64 ++ [move .x19 .x0, move .x20 .x1, move .x21 .x2]

def arguments (site : Site) : List Arm64.Instr :=
  [addImm .x0 .x19 site.offset, addImm .x1 .x20 site.offset, addImm .x2 .x21 0]

def call (site : Site) : Arm64.Instr := .bl (BitVec.ofInt 64 (arm64MulDelta - site.armOffset))

def code : List Arm64.Instr :=
  capture ++ (sites.map (fun site => arguments site ++ [call site])).flatten ++ restoreCode 96#64

theorem exact_code :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp2MulFp.ARM64
