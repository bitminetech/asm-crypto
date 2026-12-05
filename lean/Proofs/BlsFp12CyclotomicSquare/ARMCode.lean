import Proofs.BlsFp12CyclotomicSquare.CallSites
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)

def capture : List Arm64.Instr := callerEnter 768 ++ [move .x19 .x0, move .x20 .x1]

def inputReg : Operand → Arm64.Reg
  | .input _ => .x20
  | .scratch _ => .sp

def outputReg : Destination → Arm64.Reg
  | .output _ => .x19
  | .scratch _ => .sp

def arguments (site : Site) : List Arm64.Instr :=
  let dst := site.destination
  let a := site.operation.first
  let loadB := fun b => addImm .x2 (inputReg b) b.offset
  [addImm .x0 (outputReg dst) dst.offset, addImm .x1 (inputReg a) a.offset] ++
    site.operation.second.toList.map loadB

def call (site : Site) (offset : Nat) : Arm64.Instr :=
  .bl (BitVec.ofInt 64 (site.operation.callee.armDelta - offset))

def stages := plan.zip arm64CallOffsets

def code : List Arm64.Instr :=
  capture ++ (stages.map (fun (site, off) => arguments site ++ [call site off])).flatten ++
    callerLeave 768

set_option maxRecDepth 16000 in
theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsFp12CyclotomicSquare.ARM64
