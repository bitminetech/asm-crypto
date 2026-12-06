import Proofs.BlsFp2Inverse.X86MulStage

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpInverse.X86_64 (limbs_kept)
open Crypto.BlsFpMul.X86_64 (Inputs pushed scratchRegion stackRegion readLimbs pack_words
  modulusWords constantWord savedBase)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)

theorem spill_valid {base : Val} {c : Invocation base} {entry : Cpu}
    (sp : entry.regs.get .rsp = c.cpu.regs.get .rsp - 160#64) :
    (scratchRegion entry).Valid := by
  have slice : scratchRegion entry = regionSlice (stackRegion entry) 0 56 := by
    change (⟨savedBase entry, 56⟩ : Region) = ⟨savedBase entry + 0#64, 56⟩
    rw [BitVec.add_zero]
  rw [slice]
  exact regionSlice_valid _ _ _ (multiply_frame_valid (c := c) sp) (by change 0 + 56 ≤ 64; decide)

theorem multiply_spill_apart {base : Val} (c : Invocation base) {entry : Cpu}
    (sp : entry.regs.get .rsp = c.cpu.regs.get .rsp - 160#64) (slot : Slot) (tracked : slot.tracked) :
    (scratchRegion entry).Disjoint (slot.area (layout c.cpu)) :=
  fun p hit => nestedFrame_apart_slot c slot tracked p
    ⟨multiply_frame_inside sp p (spill_within entry p hit.1), hit.2⟩

theorem keep_mul_operand {base : Val} (c : Invocation base) {entry : Cpu}
    (sp : entry.regs.get .rsp = c.cpu.regs.get .rsp - 160#64) (slot : Slot) (tracked : slot.tracked) :
    readLimbs (pushed entry).mem (slot.area (layout c.cpu)).base =
      readLimbs entry.mem (slot.area (layout c.cpu)).base :=
  limbs_kept _ _ _ (slot_valid (valid_layout c) slot tracked) (by rw [slot_bytes])
    (spill_keeps entry (spill_valid (c := c) sp) _ (multiply_spill_apart c sp slot tracked))

theorem multiply_inputs {base : Val} {c : Invocation base} {site : Site} {before entry : Cpu}
    (kind : site.operation = .multiply) (regs : ChildRegisters site base c.cpu before entry)
    (context : CallContext c entry)
    (right : (readLimbs entry.mem ((rightSlot site).area (layout c.cpu)).base).value <
      Crypto.BlsFpNeg.modulus) : Inputs entry (codeBase base .multiply) := by
  have pointers := mul_pointers kind regs
  have apartPool : (scratchRegion entry).Disjoint (pool base) := by
    intro p hit
    have within := multiply_frame_inside regs.nested p (spill_within entry p hit.1)
    exact c.noConstantsWrite p (.inr (nestedFrame_inside c p within)) (.inr (.inr hit.2))
  have stable := spill_keeps entry (spill_valid (c := c) regs.nested) (pool base) apartPool
  have pc := regs.pc
  rw [target_image, kind] at pc
  refine ⟨regs.live, pc, ?_, ?_, ?_⟩
  · have same := limbs_kept entry.mem (pushed entry).mem (pool base) c.readPool.extent
      (by change 48 ≤ 56; decide) stable
    rw [pool_base] at same
    change modulusWords (pushed entry) (codeBase base .multiply) = modulusWords entry _ at same
    exact same.trans context.pool
  · have same := read_word_of_agreement entry.mem (pushed entry).mem (pool base)
      c.readPool.extent stable 48 (by change 48 + 8 ≤ 56; decide)
    rw [pool_base] at same
    unfold Crypto.BlsFpMul.X86_64.modulusAddress at same
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
    exact same.trans context.inverse
  · rw [pack_words, pointers.right, keep_mul_operand c regs.nested _
      (tracked_source site _ (mul_slots site kind).2)]
    exact right

end Crypto.BlsFp2Inverse.X86_64
