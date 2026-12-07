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

def scaleScope (s : CPU) := Crypto.BlsFp2MulFp.RISCV64.parameters s

theorem scale_scope_same (s : CPU) :
    Crypto.BlsFp2MulFp.RISCV64.parameters (scaleView s) = scaleScope s := by
  unfold Crypto.BlsFp2MulFp.RISCV64.parameters scaleScope
  rfl

theorem scale_code_region {base : Addr} {c : Invocation base} {s t : CPU} (e : ScaleEntry c s t)
    (i : Crypto.BlsFp2MulFp.RISCV64.Image) :
    Crypto.BlsFp2MulFp.RISCV64.extent (scaleView t) i = (Image.scale i).extent c.cpu base :=
  congrArg (fun p => Region.mk p (byteLength i.bytes+2)) (scale_image_address e.pc i)

theorem scale_leaf_only {base : Addr} {c : Invocation base} {s t : CPU} (e : ScaleEntry c s t)
    (p : Addr) (h : (scaleScope t).protected p) : (scope base c.cpu).protected p := by
  let geo := scale_geometry e
  let win := scale_windows c
  rw [← scale_scope_same] at h
  rcases h with ((⟨i,code⟩ | pool | ⟨input | literal,_⟩)) | out | stack
  · exact .inl (.inl ⟨.scale i,scale_code_region e i ▸ code⟩)
  · exact .inl (.inr (.inr (.inr (.inl (geo.pool ▸ pool)))))
  · exact .inr (.inr (scratch_inside c p (win.sourceInside p (geo.src ▸ input))))
  · exact .inl (.inr (.inl (geo.scalar ▸ literal)))
  · exact .inr (.inl (win.resultInside p (geo.dst ▸ out)))
  · exact .inr (.inr (scale_frame_inside c p (geo.stack ▸ stack)))

theorem scale_narrow_code {base : Addr} {c : Invocation base} {s t : CPU} (e : ScaleEntry c s t) :
    Crypto.BlsFp2MulFp.RISCV64.Placed (scaleView t) (scaleView t) := by
  have protect (i : Crypto.BlsFp2MulFp.RISCV64.Image) (off : Nat) (fits : off < byteLength i.bytes+2) :
      (scaleScope t).protected (i.addr (scaleView t)+BitVec.ofNat 64 off) := by
    rw [← scale_scope_same]
    apply Or.inl
    apply Or.inl
    refine ⟨i,?_⟩
    exact caller_region_contains_offset (Crypto.BlsFp2MulFp.RISCV64.extent (scaleView t) i)
      ((scale_code_region e i).symm ▸ (e.ctx.mapped.sail (.scale i)).window.noWrap) off fits
  refine ⟨?_,?_,?_⟩
  · intro i off fits
    change UInt8.ofBitVec ((restrictMem (scaleScope t) t.mem).read8 (i.addr (scaleView t)+BitVec.ofNat 64 off)) = _
    rw [restricted_read8,scale_image_address (origin := c.cpu) e.pc]
    exact e.ctx.mapped.loaded (.scale i) off fits
  · intro i
    have right := (e.ctx.mapped.sail (.scale i)).executable
    change (restrictMem (scaleScope t) t.mem).canExec (i.addr (scaleView t)) (byteLength i.bytes+2) = true
    rw [restricted_exec (protect i),scale_image_address (origin := c.cpu) e.pc]
    exact right
  · intro i
    rw [scale_image_address (origin := c.cpu) e.pc]
    exact (e.ctx.mapped.grants (.scale i)).align

end Crypto.BlsPsi2.RISCV64
