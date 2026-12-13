import Proofs.BlsFp2SquareStandard.RISCVInvocation
import Proofs.BlsFp2SquareStandard.RISCVCall
import Proofs.BlsFp2SquareStandard.ARMWindows

namespace Crypto.BlsFp2SquareStandard.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Mul (temporaryRegion fieldRegion coefficientAddress coeff_inside coeff_valid)
open Crypto.BlsFp2SquareStandard.ARM64 (Window Destination Left Right actual_windows)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def layout (s : CPU) : Layout := ⟨s.reg 11, s.reg 10, s.reg 2 - 304#64, slice (stack s) 0 80⟩

theorem wrapper_offset (s : CPU) : (layout s).scratch = (stack s).base + 80#64 := by
  change s.reg 2 - 304#64 = s.reg 2 - 384#64 + 80#64
  bv_omega

theorem scratch_region (s : CPU) : temporaryRegion (layout s).scratch = slice (stack s) 80 192 := by
  rw [temporaryRegion, wrapper_offset]
  rfl

theorem scratch_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (temporaryRegion (layout c.cpu).scratch).Contains p → (stack c.cpu).Contains p := by
  rw [scratch_region]
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 384; decide) (by decide) p

theorem spill_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (layout c.cpu).leafSpill.Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 0 80 c.stackValid (by change _ ≤ 384; decide) (by decide) p

theorem spill_valid {base : Addr} (c : Invocation base) : (layout c.cpu).leafSpill.Valid :=
  slice_valid _ 0 80 c.stackValid (by change _ ≤ 384; decide) (by decide)

theorem layout_valid {base : Addr} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.inputValid, c.resultValid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scratch_region]; exact slice_valid _ _ _ c.stackValid (by change _ ≤ 384; decide) (by decide)
  · intro p ⟨scratch, input⟩; exact c.stackSepInput p ⟨scratch_inside c p scratch, input⟩
  · intro p ⟨scratch, output⟩; exact c.stackSepResult p ⟨scratch_inside c p scratch, output⟩
  · intro p ⟨spill, input⟩; exact c.stackSepInput p ⟨spill_inside c p spill, input⟩
  · intro p ⟨spill, output⟩; exact c.stackSepResult p ⟨spill_inside c p spill, output⟩
  · rw [scratch_region]
    exact slices_disjoint (stack c.cpu) 0 80 80 192 c.stackValid
      (by decide) (by change _ ≤ 384; decide) (by decide) (by decide)

structure Pointers (start curr : CPU) : Prop where
  output : curr.reg 9 = (layout start).output
  input : curr.reg 18 = (layout start).input
  scratch : curr.reg 2 = (layout start).scratch

theorem Pointers.resolve {s curr : CPU} (ptrs : Pointers s curr) (slot : Slot) :
    resolved curr slot = (layout s).resolve slot := by
  cases slot
  · simp only [resolved, Layout.resolve, ptrs.input]
  · simp only [resolved, Layout.resolve, ptrs.scratch]
  · simp only [resolved, Layout.resolve, ptrs.output]

theorem capture_pointers (s : CPU) : Pointers s (Crypto.AES128CTR.RISCV64.runDecoded capture s) :=
  ⟨(captured s).result, (captured s).left, (captured s).stack⟩

theorem known_field {base : Addr} (c : Invocation base) (w : Window) :
    (fieldRegion (w.base (layout c.cpu))).Valid := by
  cases w
  · exact coeff_valid _ c.inputValid _
  · exact Crypto.BlsFp2Mul.slot_valid (layout_valid c).asMul _
  · exact coeff_valid _ c.resultValid _

theorem spill_disjoint {base : Addr} (c : Invocation base) (w : Window) :
    (layout c.cpu).leafSpill.Disjoint (fieldRegion (w.base (layout c.cpu))) := by
  intro p ⟨spill, area⟩
  have ready := layout_valid c
  cases w with
  | input i => exact ready.spillInput p ⟨spill, coeff_inside _ c.inputValid i p area⟩
  | scratch i => exact ready.spillScratch p ⟨spill, Crypto.BlsFp2Mul.slot_inside ready.asMul i p area⟩
  | output i => exact ready.spillOutput p ⟨spill, coeff_inside _ c.resultValid i p area⟩

end Crypto.BlsFp2SquareStandard.RISCV64
