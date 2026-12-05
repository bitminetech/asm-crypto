import Proofs.BlsFp12Mul.CallSites
import Proofs.BlsFp12Conjugate.ARMCode

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.BlsFp12Conjugate.ARM64 (move copyPair)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)

def capture : List Arm64.Instr := callerEnter 1152 ++ [move .x19 .x0, move .x20 .x1, move .x21 .x2]

def baseReg : Operand → Arm64.Reg
  | .left _ => .x20
  | .right _ => .x21
  | .scratch _ => .sp

def outputInstr : Output → Arm64.Instr
  | .scratch i => addImm .x0 .sp (BitVec.ofNat 12 (288 * i.val))
  | .low => addImm .x0 .x19 0

def arguments (site : Site) : List Arm64.Instr :=
  outputInstr site.output ::
    ([.x1, .x2].zip site.operation.inputs).map (fun (r, operand) =>
      addImm r (baseReg operand) operand.offset)

def call (site : Site) (offset : Nat) : Arm64.Instr :=
  .bl (BitVec.ofInt 64 (site.operation.callee.armDelta - offset))

def copyArgs : List Arm64.Instr := [addImm .x11 .sp 576, addImm .x12 .x19 288]

def copy : List Arm64.Instr := (List.replicate 18 copyPair).flatten

def code : List Arm64.Instr :=
  capture ++ ((plan.zip arm64CallOffsets).map (fun (site, off) => arguments site ++ [call site off])).flatten ++
    copyArgs ++ copy ++ callerLeave 1152

set_option maxRecDepth 14000 in
theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp12Mul.ARM64
