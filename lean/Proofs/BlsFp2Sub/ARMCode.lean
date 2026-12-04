import Models.BlsFp2SubImage
import Proofs.BlsFp2Add.ARMCode
import Proofs.BlsFpSub.ARMEffects

namespace Crypto.BlsFp2Sub.ARM64

open Crypto.BlsFp2Add.ARM64 (inputs stores)
open Crypto.BlsFpSub.ARM64 (differences constants mask correction)

def phaseStart (high : Bool) : Nat := if high then 128 else 0

def locate (high : Bool) : List Arm64.Instr :=
  [.adr false .x16 (BitVec.ofInt 64 (arm64ReferenceDelta - (phaseStart high : Int) - 52))]

def phase (high : Bool) : List Arm64.Instr :=
  inputs high ++ differences ++ locate high ++ constants ++ mask ++ correction ++ stores high

def code : List Arm64.Instr := phase false ++ phase true ++ [.ret .lr]

set_option maxRecDepth 8192 in
theorem exact_code :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsFp2Sub.ARM64
