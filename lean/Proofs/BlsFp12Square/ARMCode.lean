import Proofs.BlsFp12Square.CallSites
import Proofs.BlsFp12Conjugate.ARMCode

namespace Crypto.BlsFp12Square.ARM64

open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)

def capture : List Arm64.Instr := callerEnter 864 ++ [move .x19 .x0, move .x20 .x1]

def baseReg : Operand → Arm64.Reg
  | .input _ => .x20
  | .scratch _ => .sp

def outputInstr : Destination → Arm64.Instr
  | .scratch i => addImm .x0 .sp (BitVec.ofNat 12 (288 * i.val))
  | .result i => addImm .x0 .x19 (BitVec.ofNat 12 (288 * i.val))

def arguments (site : Site) : List Arm64.Instr :=
  outputInstr site.destination ::
    ([.x1, .x2].zip site.operation.inputs).map (fun (r, operand) =>
      addImm r (baseReg operand) operand.offset)

def call (site : Site) (offset : Nat) : Arm64.Instr :=
  .bl (BitVec.ofInt 64 (armDelta site.operation.callee - offset))

def code : List Arm64.Instr :=
  capture ++ ((plan.zip arm64CallOffsets).map (fun (site, off) => arguments site ++ [call site off])).flatten ++
    callerLeave 864

set_option maxRecDepth 14000 in
theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp12Square.ARM64
