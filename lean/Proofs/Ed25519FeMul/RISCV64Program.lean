import Models.Ed25519FeMulImage
import Proofs.X25519Mul.RISCV64Program

namespace Crypto.Ed25519.FeMul.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar stores)
open Crypto.X25519.Mul.RISCV64 (move entry product scale sumLow foldTop foldLast exit)

def argumentPermutation : List Op := [move 5 10, move 10 12, move 12 11, move 11 5]

def program : List Op :=
  [scalar (.addi 2 2 (-64)) 2] ++ argumentPermutation ++ entry.drop 1 ++
    product ++ scale ++ sumLow ++ foldTop ++ foldLast ++ stores ++ [scalar (.addi 10 0 0) 2] ++ exit

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exact_program : instructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.Ed25519.FeMul.RISCV64
