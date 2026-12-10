import Models.Ed25519FeMulImage
import Proofs.X25519Mul.ARM64Program

namespace Crypto.Ed25519.FeMul.ARM64

open Crypto.X25519.Mul.ARM64 (mov movz product readProduct multiplyHighBy38 addLowProducts addHighProducts foldTop foldLast)
open Crypto.X25519.Add.ARM64 (loads stores)

def argumentPermutation : List Arm64.Instr :=
  [mov .x16 .x0, mov .x0 .x2, mov .x2 .x1, mov .x1 .x16]

def program : List Arm64.Instr :=
  [.addSubImm .W64 .SUB .sp .sp 64#12 false] ++ argumentPermutation ++ loads ++
    [movz .x11 0, movz .x12 0, movz .x13 0] ++ product ++ readProduct ++
    multiplyHighBy38 ++ addLowProducts ++ addHighProducts ++ foldTop ++ foldLast ++
    stores ++ [movz .x0 0, .addSubImm .W64 .ADD .sp .sp 64#12 false, .ret .lr]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exact_program : instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

end Crypto.Ed25519.FeMul.ARM64
