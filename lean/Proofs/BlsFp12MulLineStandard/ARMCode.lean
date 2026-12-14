import Proofs.BlsFp12MulLineStandard.CallSites
import Proofs.BlsFp6Mul.ARMCode

namespace Crypto.BlsFp12MulLineStandard.ARM64

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)

def enter : List Instr :=
  callerEnter 480 ++ [move .x19 .x2, move .x20 .x0, addImm .x21 .x0 288, move .x22 .x1]

def leave : List Instr :=
  [.logicalShift .W32 .ORR .x0 .xzr .xzr .LSL 0] ++ callerLeave 480

def baseRegister : SlotGroup → Reg
  | .input i => match i.val with | 0 => .x20 | 1 => .x21 | _ => .x22
  | .work => .sp
  | .result => .x19

def arguments (site : Site) : List Instr :=
  (List.zip [Reg.x0, .x1, .x2] site.arguments).map fun (reg, operand) =>
    addImm reg (baseRegister operand.group) (BitVec.ofNat 12 operand.offset)

def call (site : Site) (offset : Nat) : Instr :=
  .bl (BitVec.ofInt 64 (site.operation.armDelta - offset))

def stages : List (Site × Nat) := plan.zip arm64CallOffsets

def code : List Instr :=
  enter ++ (stages.map fun (site, offset) => arguments site ++ [call site offset]).flatten ++ leave

set_option maxRecDepth 16000 in
theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsFp12MulLineStandard.ARM64
