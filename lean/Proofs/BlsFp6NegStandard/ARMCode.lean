import Models.BlsFp6NegStandardImage
import Proofs.BlsFpNeg.ARM64Code
import Proofs.X25519Mul.ARM64Program

namespace Crypto.BlsFp6NegStandard.ARM64


open Arm64 (Instr)
open Crypto.BlsFpNeg.ARM64 (testZero loadConstants difference mask)

def offset (lane : Fin 6) : BitVec 64 := BitVec.ofNat 64 (48 * lane.val)
def phaseStart (lane : Fin 6) : Nat := 116 * lane.val

def loads (lane : Fin 6) : List Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x0 (offset lane)),
   .ldp .W64 false .x5 .x6 (.Offset .x0 (offset lane + 16)),
   .ldp .W64 false .x7 .x8 (.Offset .x0 (offset lane + 32))]

def locate (lane : Fin 6) : List Instr :=
  [.adr false .x16 (BitVec.ofInt 64 (arm64ReferenceDelta - (phaseStart lane : Int) - 40))]

def stores (lane : Fin 6) : List Instr :=
  [.stp .W64 .x9 .x10 (.Offset .x1 (offset lane)),
   .stp .W64 .x11 .x12 (.Offset .x1 (offset lane + 16)),
   .stp .W64 .x13 .x14 (.Offset .x1 (offset lane + 32))]

def phase (lane : Fin 6) : List Instr :=
  loads lane ++ testZero ++ locate lane ++ loadConstants ++ difference ++ mask ++ stores lane

def setStatus : Instr := Crypto.X25519.Mul.ARM64.movz .x0 0

def code : List Instr := phase 0 ++ phase 1 ++ phase 2 ++ phase 3 ++ phase 4 ++ phase 5 ++ [setStatus, .ret .lr]

set_option maxRecDepth 8192 in
theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsFp6NegStandard.ARM64
