import Models.BlsFp2NegLegacyImage
import Proofs.BlsFpNeg.ARM64Code

namespace Crypto.BlsFp2Neg.ARM64

open Arm64 (Instr)
open Crypto.BlsFpNeg.ARM64 (testZero loadConstants difference mask)

def offset (upper : Bool) : BitVec 64 := if upper then 48 else 0
def phaseStart (upper : Bool) : Nat := if upper then 116 else 0

def loads (upper : Bool) : List Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x1 (offset upper)),
   .ldp .W64 false .x5 .x6 (.Offset .x1 (offset upper + 16)),
   .ldp .W64 false .x7 .x8 (.Offset .x1 (offset upper + 32))]

def locate (upper : Bool) : List Instr :=
  [.adr false .x16 (BitVec.ofInt 64 (BlsFp2NegLegacy.arm64ReferenceDelta - (phaseStart upper : Int) - 40))]

def stores (upper : Bool) : List Instr :=
  [.stp .W64 .x9 .x10 (.Offset .x0 (offset upper)),
   .stp .W64 .x11 .x12 (.Offset .x0 (offset upper + 16)),
   .stp .W64 .x13 .x14 (.Offset .x0 (offset upper + 32))]

def phase (upper : Bool) : List Instr :=
  loads upper ++ testZero ++ locate upper ++ loadConstants ++ difference ++ mask ++ stores upper

def code : List Instr := phase false ++ phase true ++ [.ret .lr]

set_option maxRecDepth 8192 in
theorem exact_code : BlsFp2NegLegacy.arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsFp2Neg.ARM64
