import Proofs.BlsFp2Inverse.RISCVInverseGeometry

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid stackRegion_slice frame_base_end)
open Crypto.BlsFpPow.RISCV64.Standard (Window)

theorem even_offset (p : Addr) (n : Nat) (code : p.toNat % 2 = 0) (aligned : n % 2 = 0) :
    (p + BitVec.ofNat 64 n).toNat % 2 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  omega

theorem nested_valid {base : Addr} (c : Invocation base) : (nestedFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 0 + 1120 ≤ 1248; decide)

theorem nested_ram {base : Addr} (c : Invocation base) :
    RAMWindow (nestedFrame c.cpu).base 1120 := by
  change RAMWindow ((frame c.cpu).base + 0#64) 1120
  rw [BitVec.add_zero]
  exact c.stackRAM.prefix (by decide)

theorem temporary_ram {base : Addr} (c : Invocation base) :
    RAMWindow (temporaryArea (layout c.cpu)).base (temporaryArea (layout c.cpu)).bytes := by
  rw [temporary_slice]
  exact c.stackRAM.offset (k := 1120) (size := 96) (by decide) (by decide)

theorem slot_window {base : Addr} (c : Invocation base) (slot : Slot) (tracked : slot.tracked) :
    Window (slot.area (layout c.cpu)) := by
  refine ⟨slot_valid (valid_layout c) slot tracked, slot_aligned c slot tracked, ?_⟩
  have choose (r : Region) (window : RAMWindow r.base r.bytes) (size : r.bytes = 96)
      (n : Nat) (allowed : n = 0 ∨ n = 48) :
      RAMWindow (regionSlice r n 48).base (regionSlice r n 48).bytes := by
    change RAMWindow (r.base + BitVec.ofNat 64 n) 48
    exact window.offset (by omega) (by decide)
  cases slot
  · exact choose _ c.input.ram rfl _ tracked
  · exact choose _ (temporary_ram c) rfl _ tracked
  · exact choose _ c.output.ram rfl _ tracked

theorem mapped_placement {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (image : Image) : ChunkCodePlacement (codeBytes image) (codeBase base image) s.mem :=
  ⟨(c.placement image).window, ctx.mapped.executable image, (c.placement image).packed⟩

def inverseInvocation {base : Addr} (c : Invocation base) (entry : CPU) (here : InverseAt c entry)
    (ctx : Context c entry) : Crypto.BlsFpInverse.RISCV64.Standard.Invocation (inverseAt base) := by
  refine {
    cpu := entry
    pc := here.pc
    codeAligned := c.alignedCode .inverse
    inverseCode := ctx.mapped.encoded .inverse
    inversePlacement := mapped_placement ctx .inverse
    powerCode := ctx.mapped.encoded .power
    powerPlacement := mapped_placement ctx .power
    productCode := ?_
    productPlacement := ?_
    returnAligned := ?_
    stackAligned := ?_
    stackAvailable := ?_
    stackRAM := ?_
    input := (inverse_source here).symm ▸ slot_window c (.output 0) (by decide)
    output := (inverse_result here).symm ▸ slot_window c (.temporary 0) (by decide)
    literal := c.exponent
    pool := c.pool
    one := c.one
    disjoint := ?_
    stackInput := ?_
    stackOutput := ?_
    separated := inverse_separate here
    inputRead := fun p owns => ctx.canRead p (c.readOutput p (source_in_output here p owns))
    stackRead := fun p owns => ctx.canRead p (c.readStack p (nested_inside c p (inverse_frame here ▸ owns)))
    stackWrite := fun p owns => ctx.canWrite p (c.writeStack p (nested_inside c p (inverse_frame here ▸ owns)))
    outputWrite := fun p owns => ctx.canWrite p (c.writeStack p (result_in_stack here p owns))
    exponentRead := fun p owns => ctx.canRead p (c.readConstants p (.inl owns))
    oneRead := fun p owns => ctx.canRead p (c.readConstants p (.inr (.inl owns)))
    poolRead := fun p owns => ctx.canRead p (c.readConstants p (.inr (.inr (.inl owns))))
    exponentMatch := ctx.exponent
    oneMatch := ctx.one
    poolMatch := ctx.pool
    inverseMatch := ctx.inverse
    inputReduced := here.canonical }
  · rw [inverse_product]
    exact ctx.mapped.encoded .multiply
  · rw [inverse_product]
    exact mapped_placement ctx .multiply
  · change (entry.reg 1).toNat % 2 = 0
    rw [here.link]
    exact even_offset base _ (c.alignedCode .wrapper) (by decide)
  · change (entry.reg 2).toNat % 16 = 0
    rw [here.stack]
    have complete := temporary_end c
    have aligned := c.stackAligned
    omega
  · change 1120 ≤ (entry.reg 2).toNat
    rw [here.stack]
    have complete := temporary_end c
    have space := c.stackAvailable
    change 1248 ≤ _ at space
    omega
  · rw [inverse_frame here]
    exact nested_ram c
  · rw [inverse_source here, inverse_result here]
    exact slots_apart (valid_layout c) _ _ (by decide) (by decide) (by decide)
  · rw [inverse_source here, inverse_frame here]
    exact nested_apart c (.output 0) (by decide)
  · rw [inverse_result here, inverse_frame here]
    exact nested_apart c (.temporary 0) (by decide)

end Crypto.BlsFp2Inverse.RISCV64
