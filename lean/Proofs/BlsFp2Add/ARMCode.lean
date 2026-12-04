import Models.BlsFp2AddImage
import Proofs.BlsFpAdd.ARMArithmetic
import Proofs.BlsFpSub.ARMEffects

namespace Crypto.BlsFp2Add.ARM64

open Crypto.BlsFpAdd.ARM64 (additions reduce select)
open Crypto.BlsFpSub.ARM64 (constants)
open Crypto.X25519.Add (Word)

def offset (high : Bool) : Word := if high then 48 else 0

def inputs (high : Bool) : List Arm64.Instr :=
  let off := offset high
  [.ldp .W64 false .x3 .x4 (.Offset .x1 off),
   .ldp .W64 false .x5 .x6 (.Offset .x1 (off + 16)),
   .ldp .W64 false .x7 .x8 (.Offset .x1 (off + 32)),
   .ldp .W64 false .x9 .x10 (.Offset .x2 off),
   .ldp .W64 false .x11 .x12 (.Offset .x2 (off + 16)),
   .ldp .W64 false .x13 .x14 (.Offset .x2 (off + 32))]

def stores (high : Bool) : List Arm64.Instr :=
  let off := offset high
  [.stp .W64 .x3 .x4 (.Offset .x0 off),
   .stp .W64 .x5 .x6 (.Offset .x0 (off + 16)),
   .stp .W64 .x7 .x8 (.Offset .x0 (off + 32))]

def phaseStart (high : Bool) : Nat := if high then 132 else 0

def locate (high : Bool) : List Arm64.Instr :=
  [.adr false .x16 (BitVec.ofInt 64 (arm64ReferenceDelta - (phaseStart high : Int) - 52))]

def phase (high : Bool) : List Arm64.Instr :=
  inputs high ++ additions ++ locate high ++ constants ++ reduce ++ select ++ stores high

def code : List Arm64.Instr := phase false ++ phase true ++ [.ret .lr]

set_option maxRecDepth 8192 in
theorem exact_code :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsFp2Add.ARM64
