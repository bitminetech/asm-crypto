import Proofs.BlsFp2Inverse.CallSites
import Proofs.BlsFp12Conjugate.ARMCode

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm subImm)

def enter : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32#64)), addImm .x29 .sp 0,
   .stp .W64 .x19 .x20 (.Offset .sp 16#64), subImm .sp .sp 96,
   move .x19 .x1, move .x20 .x0]

def leave : List Instr :=
  [.moveWide .W64 .MOVZ .x0 0#16 0, addImm .sp .sp 96,
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 32#64), .ret .lr]

def baseRegister : Slot → Reg
  | .input _ => .x20
  | .temporary _ => .sp
  | .output _ => .x19

def byteOffset : Slot → BitVec 12
  | .input n | .temporary n | .output n => BitVec.ofNat 12 n

def arguments (site : Site) : List Instr :=
  (List.zip [Reg.x0, .x1, .x2] site.arguments).map fun (reg, slot) =>
    addImm reg (baseRegister slot) (byteOffset slot)

def call (site : Site) : Instr :=
  .bl (BitVec.ofInt 64 (site.operation.armDelta - site.armOffset))

def code : List Instr :=
  enter ++ (sites.map (fun site => arguments site ++ [call site])).flatten ++ leave

theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsFp2Inverse.ARM64
