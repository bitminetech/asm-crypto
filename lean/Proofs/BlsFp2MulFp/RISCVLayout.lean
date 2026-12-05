import Proofs.BlsFp2MulFp.RISCVInvocation
import Proofs.BlsFp2MulFp.RISCVCall
import Proofs.BlsFp2MulFp.ARMWindows

namespace Crypto.BlsFp2MulFp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Mul (fieldRegion coefficientAddress coeff_inside coeff_valid)
open Crypto.BlsFp2MulFp.ARM64 (Window Destination Left Right)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def layout (s : CPU) : Layout := ⟨s.reg 10, s.reg 11, s.reg 12, slice (stack s) 0 80⟩

theorem wrapper_offset (s : CPU) : s.reg 2 - 112#64 = (stack s).base + 80#64 := by
  change s.reg 2 - 112#64 = s.reg 2 - 192#64 + 80#64
  bv_omega

theorem spill_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (layout c.cpu).spill.Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 0 80 c.stackValid (by change _ ≤ 192; decide) (by decide) p

theorem spill_valid {base : Addr} (c : Invocation base) : (layout c.cpu).spill.Valid :=
  slice_valid _ 0 80 c.stackValid (by change _ ≤ 192; decide) (by decide)

theorem layout_valid {base : Addr} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.resultValid, c.inputValid, c.scalarValid, c.inputAlias, c.resultSepScalar, ?_, ?_, ?_⟩
  · intro p ⟨spill, output⟩; exact c.stackSepResult p ⟨spill_inside c p spill, output⟩
  · intro p ⟨spill, input⟩; exact c.stackSepInput p ⟨spill_inside c p spill, input⟩
  · intro p ⟨spill, scalar⟩; exact c.stackSepScalar p ⟨spill_inside c p spill, scalar⟩

structure Pointers (start curr : CPU) : Prop where
  output : curr.reg 9 = (layout start).output
  input : curr.reg 18 = (layout start).input
  scalar : curr.reg 19 = (layout start).scalar
  stack : curr.reg 2 = start.reg 2 - 112#64

theorem Pointers.destination {s curr : CPU} (p : Pointers s curr) (site : Site) :
    curr.reg 9 + BitVec.ofNat 64 site.offset = (Destination site).base (layout s) := by
  rw [p.output]
  cases site <;> rfl

theorem Pointers.left {s curr : CPU} (p : Pointers s curr) (site : Site) :
    curr.reg 18 + BitVec.ofNat 64 site.offset = (Left site).base (layout s) := by
  rw [p.input]
  cases site <;> rfl

theorem capture_pointers (s : CPU) : Pointers s (Crypto.AES128CTR.RISCV64.runDecoded capture s) :=
  ⟨(captured s).result, (captured s).left, (captured s).scalar, (captured s).stack⟩

theorem known_field {base : Addr} (c : Invocation base) (w : Window) :
    (fieldRegion (w.base (layout c.cpu))).Valid := by
  cases w
  · exact coeff_valid _ c.inputValid _
  · exact c.scalarValid
  · exact coeff_valid _ c.resultValid _

theorem spill_disjoint {base : Addr} (c : Invocation base) (w : Window) :
    (layout c.cpu).spill.Disjoint (fieldRegion (w.base (layout c.cpu))) := by
  intro p ⟨spill, area⟩
  have ready := layout_valid c
  cases w with
  | input i => exact ready.spillInput p ⟨spill, coeff_inside _ c.inputValid i p area⟩
  | scalar => exact ready.spillScalar p ⟨spill, area⟩
  | output i => exact ready.spillOutput p ⟨spill, coeff_inside _ c.resultValid i p area⟩

end Crypto.BlsFp2MulFp.RISCV64
