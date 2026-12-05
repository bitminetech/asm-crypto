import Proofs.BlsFp12MulLine.CallSites
import Proofs.BlsFp12Conjugate.ARMCode

namespace Crypto.BlsFp12MulLine.ARM64

open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)

def capture : List Arm64.Instr := callerEnter 1344 ++ [move .x19 .x0, move .x20 .x1]

def baseReg : Operand → Arm64.Reg
  | .line _ => .x20
  | .writable (.accumulator _) => .x19
  | .writable (.scratch _) => .sp

def arguments (site : Site) : List Arm64.Instr :=
  ([.x0, .x1, .x2].zip site.arguments).map (fun (r, operand) => addImm r (baseReg operand) operand.offset)

def call (site : Site) (offset : Nat) : Arm64.Instr :=
  .bl (BitVec.ofInt 64 (site.callee.armDelta - offset))

def code : List Arm64.Instr :=
  capture ++ ((plan.zip arm64CallOffsets).map (fun (site, off) => arguments site ++ [call site off])).flatten ++
    callerLeave 1344

set_option maxRecDepth 14000 in
theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp12MulLine.ARM64
