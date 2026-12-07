import Proofs.BlsFp12Inverse.Memory
import Proofs.BlsFp6Inverse.ARMCode

namespace Crypto.BlsFp12Inverse.ARM64

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)

def enter : List Instr :=
  callerEnter 576 ++ [move .x19 .x1, move .x20 .x0]

def leave : List Instr :=
  [.moveWide .W64 .MOVZ .x0 0 0] ++ callerLeave 576

def baseRegister : Group → Reg
  | .input => .x20
  | .scratch => .sp
  | .result => .x19

def arguments (site : Site) : List Instr :=
  (List.zip [Reg.x0, .x1, .x2] site.arguments).map fun (reg, pointer) =>
    addImm reg (baseRegister pointer.group) (BitVec.ofNat 12 pointer.offset)

def call (site : Site) (offset : Nat) : Instr :=
  .bl (BitVec.ofInt 64 (site.operation.armDelta - offset))

def stages : List (Site × Nat) := plan.zip arm64CallOffsets

def code : List Instr :=
  enter ++ (stages.map fun (site, offset) => arguments site ++ [call site offset]).flatten ++ leave

set_option maxRecDepth 16000 in
theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsFp12Inverse.ARM64
