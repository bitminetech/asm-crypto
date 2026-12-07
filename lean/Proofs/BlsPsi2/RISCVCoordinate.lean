import Proofs.BlsPsi2.RISCVSerialFrame
import Proofs.BlsPsi2.MemoryPlan

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.BlsFp6MulV (representative)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpPow.RISCV64 (ReadSame)

theorem selected_value {base : Addr} {c : Invocation base} {y : Bool} {s : CPU}
    (b : BeforeSelect c y s) :
    readCoordinate (selectedCPU y s).mem (selectedDst c.cpu y).base =
      if finite c.cpu then readCoordinate s.mem (temporary (pointArea c.cpu).base).base
      else readCoordinate s.mem (selectedDst c.cpu y).base := by
  have e := select_entry b
  have same : (selectCPU y s).mem = s.mem := (select_arguments s y).1.mem
  have out := (select_stage b).2.1
  have memory := out.memory
  unfold pickWord at memory
  rw [e.dst,e.src,same] at memory
  exact (congrArg (fun m : Arm64.Memory => readCoordinate m (selectedDst c.cpu y).base) memory).trans
    (select_observed_value _ _ _ _)

theorem read_agrees {m n : Arm64.Memory} (region : Region) (width : region.bytes = 96) (fits : region.Valid)
    (same : ReadSame m n region) : readCoordinate m region.base = readCoordinate n region.base := by
  have eq : Crypto.BlsFp6Neg.fp2Region region.base = region := by
    cases region
    simp [Crypto.BlsFp6Neg.fp2Region] at width ⊢
    exact width.symm
  exact congrArg Coefficients.values (fp2_bytes_agree _ _ (eq.symm ▸ fits) (eq.symm ▸ same))

attribute [local irreducible] affineCPU scaleCPU in
theorem scaled_keeps {base : Addr} {c : Invocation base} {a u : CPU}
    (l : AffineResult (affineCall c) a) (o : Outer c a u) (p : Addr)
    (noStack : ¬(frame c.cpu).Contains p) (noTemp : ¬(temporary (pointArea c.cpu).base).Contains p) :
    u.mem.cells p = c.cpu.mem.cells p := by
  have e := affine_entry c
  have geo := affine_geometry e
  have before := l.frame p
  change (¬(Crypto.BlsG2Affine.RISCV64.frame (affineCPU c.cpu)).Contains p) →
    (¬(Crypto.BlsG2Affine.RISCV64.outputArea (affineCPU c.cpu)).Contains p) →
    a.mem.cells p = (affineCPU c.cpu).mem.cells p at before
  rw [geo.frame,geo.output] at before
  have aMemory := before (fun h => noStack (affine_frame_inside c p h)) (fun h => noStack (scratch_inside c p h))
  exact (o.scale.unchanged p noTemp (fun h => noStack (scale_frame_inside c p h))).trans
    ((congrArg (fun m : Arm64.Memory => m.cells p) o.scaleEntry.mem).trans
      (aMemory.trans (e.unchanged p noStack)))

theorem scaled_original {base : Addr} {c : Invocation base} {a u : CPU}
    (l : AffineResult (affineCall c) a) (o : Outer c a u) (y : Bool) :
    readCoordinate u.mem (selectedDst c.cpu y).base =
      readCoordinate c.cpu.mem (selectedDst c.cpu y).base := by
  have fit := coordinate_valid c.point.extent (outputCoordinate y)
  apply read_agrees _ (by cases y <;> rfl) fit
  intro p h
  exact scaled_keeps l o p
    (fun stack => c.pointStack p ⟨coordinate_inside c.point.extent _ p h,stack⟩)
    (fun temp => temporary_disjoint c.point.extent (by cases y <;> decide) p ⟨temp,h⟩)

end Crypto.BlsPsi2.RISCV64
