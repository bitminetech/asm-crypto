import Models.BlsFp6SubImage
import Proofs.BlsFpSub.ARMEffects

namespace Crypto.BlsFp6Sub.ARM64

open Crypto.BlsFpSub.ARM64 (differences constants mask correction)
open Crypto.X25519.Add (Word)

def offset (lane : Fin 6) : Word := BitVec.ofNat 64 (48 * lane.val)

def inputs (lane : Fin 6) : List Arm64.Instr :=
  let off := offset lane
  [.ldp .W64 false .x3 .x4 (.Offset .x1 off),
   .ldp .W64 false .x5 .x6 (.Offset .x1 (off + 16)),
   .ldp .W64 false .x7 .x8 (.Offset .x1 (off + 32)),
   .ldp .W64 false .x9 .x10 (.Offset .x2 off),
   .ldp .W64 false .x11 .x12 (.Offset .x2 (off + 16)),
   .ldp .W64 false .x13 .x14 (.Offset .x2 (off + 32))]

def stores (lane : Fin 6) : List Arm64.Instr :=
  let off := offset lane
  [.stp .W64 .x3 .x4 (.Offset .x0 off),
   .stp .W64 .x5 .x6 (.Offset .x0 (off + 16)),
   .stp .W64 .x7 .x8 (.Offset .x0 (off + 32))]

def phaseStart (lane : Fin 6) : Nat := 128 * lane.val

def locate (lane : Fin 6) : List Arm64.Instr :=
  [.adr false .x16 (BitVec.ofInt 64 (arm64ReferenceDelta - (phaseStart lane : Int) - 52))]

def phase (lane : Fin 6) : List Arm64.Instr :=
  inputs lane ++ differences ++ locate lane ++ constants ++ mask ++ correction ++ stores lane

def code : List Arm64.Instr := phase 0 ++ phase 1 ++ phase 2 ++ phase 3 ++ phase 4 ++ phase 5 ++ [.ret .lr]

set_option maxRecDepth 18000 in
theorem exact_code :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsFp6Sub.ARM64
