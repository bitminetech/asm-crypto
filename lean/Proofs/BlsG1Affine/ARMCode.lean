import Proofs.BlsG1Affine.CallSites
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.BlsG1Affine.ARM64

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)

def enter : List Instr := callerEnter 144 ++ [move .x19 .x1, move .x20 .x0]

def leave : List Instr := [.moveWide .W32 .MOVZ .x0 0#16 0] ++ callerLeave 144

def baseRegister : Buffer → Reg
  | .input => .x20
  | .temporary => .sp
  | .output => .x19

def arguments (site : Site) : List Instr :=
  (List.zip [Reg.x0, .x1, .x2] site.arguments).map fun (reg, operand) =>
    addImm reg (baseRegister operand.buffer) (BitVec.ofNat 12 operand.offset)

def call (site : Site) (offset : Nat) : Instr :=
  .bl (BitVec.ofInt 64 (site.operation.armDelta - offset))

def code : List Instr :=
  enter ++ ((calls.zip arm64CallOffsets).map fun (site, offset) =>
    arguments site ++ [call site offset]).flatten ++ leave

theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsG1Affine.ARM64
