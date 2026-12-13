import Proofs.BlsFp2Inverse.RISCVContext

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_slice frame_base_end)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpInverse.RISCV64.Standard (inputValue)
open Crypto.BlsFpNeg (modulus)

structure InverseAt {base : Addr} (c : Invocation base) (entry : CPU) : Prop where
  pc : entry.pc = inverseAt base
  read : entry.reg 10 = (layout c.cpu).output
  write : entry.reg 11 = (layout c.cpu).temporary
  stack : entry.reg 2 = (layout c.cpu).temporary
  link : entry.reg 1 = resume .invertNorm base
  canonical : inputValue entry < modulus

theorem inverse_at {base : Addr} {c : Invocation base} {s : CPU}
    (ptrs : Pointers c.cpu s) (pc : s.pc = base + BitVec.ofNat 64 (setupOffset .invertNorm))
    (valid : inputValue (entered .invertNorm s) < modulus) : InverseAt c (entered .invertNorm s) := by
  have regs := child_registers .invertNorm base ptrs pc
  refine ⟨regs.pc, ?_, ?_, regs.stack, regs.link, valid⟩
  · simpa [Site.sources, Slot.area, outputArea, regionSlice] using regs.sources
  · simpa [Site.destination, Slot.area, temporaryArea, regionSlice] using regs.dest

theorem inverse_source {base : Addr} {c : Invocation base} {entry : CPU} (here : InverseAt c entry) :
    Crypto.BlsFpInverse.RISCV64.Standard.inputArea entry = (Slot.output 0).area (layout c.cpu) := by
  change (⟨entry.reg 10, 48⟩ : Region) = ⟨(layout c.cpu).output + 0#64, 48⟩
  rw [here.read, BitVec.add_zero]

theorem inverse_result {base : Addr} {c : Invocation base} {entry : CPU} (here : InverseAt c entry) :
    Crypto.BlsFpInverse.RISCV64.Standard.outputArea entry = (Slot.temporary 0).area (layout c.cpu) := by
  change (⟨entry.reg 11, 48⟩ : Region) = ⟨(layout c.cpu).temporary + 0#64, 48⟩
  rw [here.write, BitVec.add_zero]

theorem inverse_frame {base : Addr} {c : Invocation base} {entry : CPU} (here : InverseAt c entry) :
    Crypto.BlsFpInverse.RISCV64.Standard.frame entry = nestedFrame c.cpu := by
  unfold Crypto.BlsFpInverse.RISCV64.Standard.frame nestedFrame frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  have placed : entry.reg 2#5 = (layout c.cpu).temporary := here.stack
  rw [placed]
  change (⟨c.cpu.reg 2 - 128#64 - 1120#64, 1120⟩ : Region) = ⟨c.cpu.reg 2 - 1248#64, 1120⟩
  rw [BitVec.sub_sub]
  rfl

theorem nested_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (nestedFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 0 + 1120 ≤ 1248; decide) p

theorem nested_apart {base : Addr} (c : Invocation base) (slot : Slot) (tracked : slot.tracked) :
    (nestedFrame c.cpu).Disjoint (slot.area (layout c.cpu)) := by
  intro p ⟨hit, slotHit⟩
  have inside := slot_inside (valid_layout c) slot tracked p slotHit
  cases slot with
  | input => exact c.inputStack p ⟨inside, nested_inside c p hit⟩
  | output => exact c.outputStack p ⟨inside, nested_inside c p hit⟩
  | temporary =>
    change (temporaryArea (layout c.cpu)).Contains p at inside
    rw [temporary_slice] at inside
    exact regionSlices_disjoint _ 0 1120 1120 96 (frame_valid c) (by decide)
      (by change 1120 + 96 ≤ 1248; decide) p ⟨hit, inside⟩

theorem source_in_output {base : Addr} {c : Invocation base} {entry : CPU} (here : InverseAt c entry)
    (p : Addr) (hit : (Crypto.BlsFpInverse.RISCV64.Standard.inputArea entry).Contains p) :
    (outputArea (layout c.cpu)).Contains p :=
  slot_inside (valid_layout c) (.output 0) (by decide) p (inverse_source here ▸ hit)

theorem result_in_stack {base : Addr} {c : Invocation base} {entry : CPU} (here : InverseAt c entry)
    (p : Addr) (hit : (Crypto.BlsFpInverse.RISCV64.Standard.outputArea entry).Contains p) : (frame c.cpu).Contains p :=
  temp_inside c p (slot_inside (valid_layout c) (.temporary 0) (by decide) p (inverse_result here ▸ hit))

theorem inverse_code_area (base : Addr) :
    Crypto.BlsFpInverse.RISCV64.Standard.inverseArea (inverseAt base) = codeArea base .inverse ∧
    Crypto.BlsFpInverse.RISCV64.Standard.powerArea (inverseAt base) = codeArea base .power ∧
    Crypto.BlsFpInverse.RISCV64.Standard.productArea (inverseAt base) = codeArea base .multiply := by
  refine ⟨rfl, rfl, ?_⟩
  unfold Crypto.BlsFpInverse.RISCV64.Standard.productArea Crypto.BlsFpPow.RISCV64.Standard.childArea
  change Crypto.BlsFpMul.RISCV64.StandardCall.codeRegion (Crypto.BlsFpInverse.RISCV64.Standard.productAt (inverseAt base)) = _
  rw [inverse_product]
  rfl

theorem inverse_writes {base : Addr} {c : Invocation base} {entry : CPU} (here : InverseAt c entry)
    (p : Addr) (owned : (Crypto.BlsFpInverse.RISCV64.Standard.scope (inverseAt base) entry).exclusive p) :
    (scope base c.cpu).exclusive p := by
  rcases owned with result | stack
  · exact .inr (result_in_stack here p result)
  · exact .inr (nested_inside c p (inverse_frame here ▸ stack))

theorem inverse_held {base : Addr} {c : Invocation base} {entry : CPU} (here : InverseAt c entry)
    (p : Addr) (held : (Crypto.BlsFpInverse.RISCV64.Standard.scope (inverseAt base) entry).protected p) :
    (scope base c.cpu).protected p := by
  rcases held with borrowed | written
  · rcases borrowed with inverse | power | multiply | pool | one | exponent | input
    · exact .inl (.inl ⟨.inverse, (inverse_code_area base).1 ▸ inverse⟩)
    · exact .inl (.inl ⟨.power, (inverse_code_area base).2.1 ▸ power⟩)
    · exact .inl (.inl ⟨.multiply, (inverse_code_area base).2.2 ▸ multiply⟩)
    · exact .inl (.inr (.inl (.inr (.inr (.inl pool)))))
    · exact .inl (.inr (.inl (.inr (.inl one))))
    · exact .inl (.inr (.inl (.inl exponent)))
    · exact .inr (.inl (source_in_output here p input))
  · exact .inr (inverse_writes here p written)

theorem inverse_separate {base : Addr} {c : Invocation base} {entry : CPU} (here : InverseAt c entry) :
    ∀ p, (Crypto.BlsFpInverse.RISCV64.Standard.scope (inverseAt base) entry).exclusive p →
      ¬(Crypto.BlsFpInverse.RISCV64.Standard.scope (inverseAt base) entry).shared p := by
  intro p writable shared
  have outer := inverse_writes here p writable
  rcases shared with inverse | power | multiply | pool | one | exponent | input
  · exact c.separated p outer (.inl ⟨.inverse, (inverse_code_area base).1 ▸ inverse⟩)
  · exact c.separated p outer (.inl ⟨.power, (inverse_code_area base).2.1 ▸ power⟩)
  · exact c.separated p outer (.inl ⟨.multiply, (inverse_code_area base).2.2 ▸ multiply⟩)
  · exact c.separated p outer (.inr (.inl (.inr (.inr (.inl pool)))))
  · exact c.separated p outer (.inr (.inl (.inr (.inl one))))
  · exact c.separated p outer (.inr (.inl (.inl exponent)))
  · rcases writable with output | stack
    · exact c.outputStack p ⟨source_in_output here p input, result_in_stack here p output⟩
    · exact c.outputStack p ⟨source_in_output here p input,
        nested_inside c p (inverse_frame here ▸ stack)⟩

end Crypto.BlsFp2Inverse.RISCV64
