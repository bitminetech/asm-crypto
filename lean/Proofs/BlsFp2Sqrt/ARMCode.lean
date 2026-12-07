import Models.BlsFp2SqrtImage
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (callerEnter)

def wrapperCode : List Instr := (arm64Instructions.mapM decodeChunk).getD []

theorem decoded : (arm64Instructions.mapM decodeChunk).isSome = true := by decide +kernel

def setup : List Instr :=
  [move .x19 .x1, move .x20 .x0,
   .adr false .x23 (BitVec.ofInt 64 (arm64ExponentDelta - arm64ExponentSite))]

def enter : List Instr := callerEnter 192 ++ setup

theorem entry_shape : wrapperCode.take 11 = enter := by decide +kernel

end Crypto.BlsFp2Sqrt.ARM64
