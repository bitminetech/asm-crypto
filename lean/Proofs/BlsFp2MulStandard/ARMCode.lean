import Models.BlsFp2MulStandardImage
import Proofs.BlsFp2Mul.ARMWideCode

namespace Crypto.BlsFp2MulStandard.ARM64

open Image
open Crypto.BlsFp2Mul.ARM64 (stp)

def move (dst src : Arm64.Reg) : Arm64.Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def update (i : Nat) (inst : Arm64.Instr) : Arm64.Instr :=
  match i with
  | 6 => move .x26 .x0
  | 7 => move .x28 .x1
  | 509 => .adr false .x27 (BitVec.ofNat 64 (arm64ModulusOffset - 4*i))
  | 831 => stp .x15 .x16 .x2 48
  | 832 => stp .x17 .x19 .x2 64
  | 833 => stp .x20 .x21 .x2 80
  | 859 => .adr false .x1 (BitVec.ofNat 64 (arm64ModulusSquaredOffset - 4*i))
  | 1169 => stp .x15 .x16 .x2 0
  | 1170 => stp .x17 .x19 .x2 16
  | 1171 => stp .x20 .x21 .x2 32
  | _ => inst

/-- Reuse the wide product and reduction instruction sequences, with the
    input-first register assignment and scoped literal placements. -/
def code : List Arm64.Instr :=
  let body := Crypto.BlsFp2Mul.ARM64.code.zipIdx.map (fun (inst, i) => update i inst)
  body.take 1172 ++ [move .x0 .xzr] ++ body.drop 1172

set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem exact_code :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code ∧
    code.length = 1180 := by decide +kernel

end Crypto.BlsFp2MulStandard.ARM64
