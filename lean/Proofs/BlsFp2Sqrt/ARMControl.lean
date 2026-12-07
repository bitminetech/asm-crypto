import Proofs.BlsFp2Sqrt.ARMCode

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64

def compareBranches : List (Nat × Reg × Bool × BitVec 64) :=
  wrapperCode.zipIdx.filterMap fun (inst, index) =>
    match inst with
    | .cbz .W64 nonzero reg displacement => some (4 * index, reg, nonzero, displacement)
    | _ => none

theorem exact_compare_branches :
    compareBranches =
      [(160, .x16, true, -20#64),
       (228, .x16, true, -12#64),
       (268, .x16, true, -20#64),
       (340, .x16, true, -20#64),
       (396, .x21, false, 68#64),
       (452, .x16, true, -36#64)] := by
  decide +kernel

theorem only_comparison_branches :
    wrapperCode.all (fun instr =>
      match instr with
      | .bCond .. | .cbz .W32 .. => false
      | _ => true) = true := by decide +kernel

end Crypto.BlsFp2Sqrt.ARM64
