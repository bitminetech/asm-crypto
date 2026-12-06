import Proofs.BlsFpSqrt.Words
import Proofs.Poly1305.ARM64Code

namespace Crypto.BlsFpSqrt.ARM64

open Crypto.Keccak256.ARM64 (decodeChunk)

def wrapperCode : List Arm64.Instr :=
  (arm64Instructions.mapM decodeChunk).getD []

def slice (start stop : Nat) : List Arm64.Instr :=
  (wrapperCode.drop (start / 4)).take ((stop - start) / 4)

def enter : List Arm64.Instr := slice 0 0x30
def squareArguments : List Arm64.Instr := slice 0x34 0x40
def compare : List Arm64.Instr := slice 0x44 0x9c
def statusBranch : List Arm64.Instr := slice 0x9c 0xa0
def success : List Arm64.Instr := slice 0xa0 0xe4
def failure : List Arm64.Instr := slice 0xe4 0x108

theorem decoded : (arm64Instructions.mapM decodeChunk).isSome = true := by
  decide +kernel

theorem path_sizes :
    enter.length = 12 ∧ squareArguments.length = 3 ∧ compare.length = 22 ∧
    statusBranch.length = 1 ∧ success.length = 17 ∧ failure.length = 9 := by
  decide +kernel

end Crypto.BlsFpSqrt.ARM64
