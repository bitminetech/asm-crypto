import Proofs.BlsPsi2.RISCVScaleParameters

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)

theorem scale_result_source {base : Addr} (c : Invocation base) :
    (temporary (pointArea c.cpu).base).Disjoint (affineArea (scratch c.cpu).base 0) := by
  let win := scale_windows c
  exact fun p h => c.pointStack p ⟨win.resultInside p h.1,scratch_inside c p (win.sourceInside p h.2)⟩

end Crypto.BlsPsi2.RISCV64
