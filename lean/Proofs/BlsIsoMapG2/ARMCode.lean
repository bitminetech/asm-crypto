import Proofs.BlsIsoMapG2.CallSites
import Proofs.BlsFp6Mul.ARMCode

namespace Crypto.BlsIsoMapG2.ARM64

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)

def enter : List Instr :=
  callerEnter 480 ++ [move .x19 .x1, move .x20 .x0, .adr false .x21 (BitVec.ofInt 64 (arm64CurveDelta - 40))]

def leave : List Instr :=
  [.logicalShift .W32 .ORR .x0 .xzr .xzr .LSL 0] ++ callerLeave 480

def baseRegister : SlotGroup → Reg
  | .input false => .x20
  | .input true => .x21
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

end Crypto.BlsIsoMapG2.ARM64
