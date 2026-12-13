import Proofs.BlsG2Affine.CallSites
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.BlsG2Affine.ARM64

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)

def enter : List Instr := callerEnter 288 ++ [move .x19 .x1, move .x20 .x0]

def leave : List Instr := [.moveWide .W32 .MOVZ .x0 0#16 0] ++ callerLeave 288

def baseRegister : Buffer → Reg
  | .input => .x20
  | .temporary => .sp
  | .output => .x19

def arguments (site : Site) : List Instr :=
  (List.zip [Reg.x0, .x1, .x2] site.nativeArguments).map fun (reg, operand) =>
    addImm reg (baseRegister operand.buffer) (BitVec.ofNat 12 operand.offset)

def call (site : Site) (offset : Nat) : Instr :=
  .bl (BitVec.ofInt 64 (site.operation.armDelta - offset))

def copyPair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16)]

def copyResult (i : Fin 2) : List Instr :=
  [addImm .x11 .sp 0, addImm .x12 .x19 (BitVec.ofNat 12 (96 * i.val))] ++
    (List.replicate 6 copyPair).flatten

def afterCall (site : Site) : List Instr :=
  match site.output with
  | .output i => copyResult i
  | _ => []

def code : List Instr :=
  enter ++ ((calls.zip arm64CallOffsets).map fun (site, offset) =>
    arguments site ++ [call site offset] ++ afterCall site).flatten ++ leave

theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsG2Affine.ARM64
