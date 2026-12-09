import Models.BlsFpMulStandardImage
import Proofs.BlsFpMul.RISCVExit

namespace Crypto.BlsFpMul.RISCV64.StandardCall

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.BlsFpMul.RISCV64

def moves : List Op :=
  [scalar (.add 5 0 10) 2, scalar (.add 10 0 12) 2,
   scalar (.add 12 0 11) 2, scalar (.add 11 0 5) 2]

def load : List Op :=
  [scalar (.load .double 13 11 0) 2, scalar (.load .double 14 11 8) 2,
   scalar (.load .double 15 11 16) 2, scalar (.load .double 16 11 24) 4,
   scalar (.load .double 17 11 32) 4, scalar (.load .double 8 11 40) 2,
   scalar (.auipc 23 4096) 4, scalar (.addi 23 23 (-1660)) 4] ++
  (accumulatorLanes ++ [9]).map (fun reg => scalar (.addi reg 0 0) 2)

def stagedEntry : List Op := Crypto.Kzg.FrMul.RISCV64.stackSaves ++ (moves ++ load)

def stagedExit : List Op := subtractCode ++ selectCode ++ storeCode ++
  [scalar (.addi 10 0 0) 2] ++ restoreCode

def stagedCode : List Op := stagedEntry ++ round 0 ++ round 8 ++ round 16 ++
  round 24 ++ round 32 ++ round 40 ++ stagedExit

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem exact : Standard.riscvInstructions.mapM decodeChunk = some stagedCode := by decide +kernel

end Crypto.BlsFpMul.RISCV64.StandardCall
