import Proofs.BlsFpMul.RISCVStandardCode
import Proofs.Poly1305.RISCV64Replay

namespace Crypto.BlsFpCanonical.RISCV64.StandardCall

open Crypto.RISCV64 (Reg)

set_option maxRecDepth 22000 in
theorem child_keeps_fixed (r : Reg) (member : r ∈ ([3#5, 4#5] : List Reg)) :
    Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.all (fun i => !(i.target == some r)) = true := by
  have checked : ∀ r ∈ ([3#5, 4#5] : List Reg),
      Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.all (fun i => !(i.target == some r)) = true := by
    decide +kernel
  exact checked r member

end Crypto.BlsFpCanonical.RISCV64.StandardCall
