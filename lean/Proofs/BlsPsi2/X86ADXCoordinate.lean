import Proofs.BlsPsi2.X86ADXSerialFrame
import Proofs.BlsPsi2.MemoryPlan
import Proofs.BlsG2Double.Representation

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXCoordinate : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFp6MulV (representative)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpPow.RISCV64 (ReadSame)

def originalPoint (s : Cpu) := Crypto.BlsPsi2.readPoint (byteView s.mem) (pointArea s).base

theorem read_agrees {m n : Arm64.Memory} (region : Region) (width : region.bytes = 96) (fits : region.Valid)
    (same : ReadSame m n region) : readCoordinate m region.base = readCoordinate n region.base := by
  have eq : Crypto.BlsFp6Neg.fp2Region region.base = region := by
    cases region
    simp [Crypto.BlsFp6Neg.fp2Region] at width ⊢
    exact width.symm
  exact congrArg Coefficients.values (fp2_bytes_agree _ _ (eq.symm ▸ fits) (eq.symm ▸ same))

theorem selected_value {base : Val} {c : Invocation base} {y : Bool} {s : Cpu}
    (b : BeforeSelect c y s) :
    readCoordinate (byteView (selectedCPU y s).mem) (selectedDst c.cpu y).base =
      if finite c.cpu then readCoordinate (byteView s.mem) (temporary (pointArea c.cpu).base).base
      else readCoordinate (byteView s.mem) (selectedDst c.cpu y).base := by
  have e := select_entry b
  have same : (selectCPU y s).mem = s.mem := (select_arguments s y b.live).1.mem
  have memory := (select_stage b).2.memory
  unfold chosenWord at memory
  rw [e.dst,e.src,same] at memory
  exact (congrArg (fun m : Arm64.Memory => readCoordinate m (selectedDst c.cpu y).base) memory).trans
    (select_observed_value _ _ _ _)

theorem old_coordinate (s : Cpu) (y : Bool) :
    readCoordinate (byteView s.mem) (selectedDst s y).base =
      representative (if y then (originalPoint s).y else (originalPoint s).x) := by
  cases y <;> exact (Crypto.BlsG2Double.bytes_value _).symm

attribute [local irreducible] affineCPU in
theorem affine_input_original {base : Val} (c : Invocation base) :
    Crypto.BlsG2Affine.X86_64.inputPoint (affineCall c).cpu = originalPoint c.cpu := by
  have e := affine_entry c
  have held (p : Val) (h : (pointArea c.cpu).Contains p) :
      (byteView (affineCPU base c.cpu).mem).cells p = (byteView c.cpu.mem).cells p :=
    congrArg (fun w => some (none,w)) (e.unchanged p (fun stack => c.pointStack p ⟨h,stack⟩))
  unfold Crypto.BlsG2Affine.X86_64.inputPoint originalPoint
  change Crypto.BlsPsi2.readPoint (byteView (affineCPU base c.cpu).mem) ((affineCPU base c.cpu).regs.get .rdi) = _
  rw [e.input]
  exact Crypto.BlsPsi2.ARM64.point_agree c.pointValid held

theorem scaled_keeps {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a}
    {events : List Event} {route} (o : Outer c a r events route) (p : Val)
    (noStack : ¬(frame c.cpu).Contains p) (noTemp : ¬(temporary (pointArea c.cpu).base).Contains p) :
    (scaledCPU base a).mem.read p = c.cpu.mem.read p := by
  have e := affine_entry c
  have old := affine_preserves r p (fun h => noStack (affine_spill_inside c p h))
    (fun h => noStack (scratch_inside c p h))
  exact (scale_outside r o.scale p (fun h => noStack (scaleFrame_inside c p h)) noTemp).trans
    ((o.scaleEntry.outside p (fun h => noStack (callSlot_inside c p h))).trans (old.trans (e.unchanged p noStack)))

theorem scaled_original {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a}
    {events : List Event} {route} (o : Outer c a r events route) (y : Bool) :
    readCoordinate (byteView (scaledCPU base a).mem) (selectedDst c.cpu y).base =
      readCoordinate (byteView c.cpu.mem) (selectedDst c.cpu y).base := by
  have fit := coordinate_valid c.pointValid (selectedCoordinate y)
  apply read_agrees _ (by cases y <;> rfl) fit
  intro p h
  exact congrArg (fun w => some (none,w)) (scaled_keeps o p
    (fun stack => c.pointStack p ⟨coordinate_inside c.pointValid _ p h,stack⟩)
    (fun temp => temporary_disjoint c.pointValid (by cases y <;> decide) p ⟨temp,h⟩))

end Crypto.BlsPsi2.X86_64.ADX
