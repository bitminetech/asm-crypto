import Proofs.BlsPsi2.RISCVScaleRights

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read8 restricted_exec)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

theorem scale_code_region {base : Addr} {c : Invocation base} {s t : CPU} (e : ScaleEntry c s t)
    (i : Crypto.BlsFp2MulFpStandard.RISCV64.ImageId) :
    Crypto.BlsFp2MulFpStandard.RISCV64.codeRegion t i = (Image.scale i).extent c.cpu base :=
  congrArg (fun p => Region.mk p (byteLength i.bytes+2)) (scale_image_address e.pc i)

theorem scale_placed {base : Addr} {c : Invocation base} {s t : CPU} (e : ScaleEntry c s t) :
    Crypto.BlsFp2MulFpStandard.RISCV64.Placed t t := by
  refine ⟨?_,?_,?_⟩
  · intro i off fits
    rw [scale_image_address (origin := c.cpu) e.pc]
    exact e.ctx.mapped.loaded (.scale i) off fits
  · intro i
    rw [scale_image_address (origin := c.cpu) e.pc]
    exact (e.ctx.mapped.sail (.scale i)).executable
  · intro i
    rw [scale_image_address (origin := c.cpu) e.pc]
    exact (e.ctx.mapped.grants (.scale i)).align

end Crypto.BlsPsi2.RISCV64
