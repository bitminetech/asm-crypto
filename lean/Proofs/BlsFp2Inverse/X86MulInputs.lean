import Proofs.BlsFp2Inverse.X86MulStage

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.BlsFpInverse.X86_64.Standard (limbs_kept)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpMul.X86_64.StandardCall (afterSave scratchRegion stackRegion savedBase)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)

theorem spill_valid {base : Val} {c : Invocation fast base} {entry : Cpu}
    (sp : entry.regs.get .rsp = c.cpu.regs.get .rsp - 160#64) :
    (scratchRegion entry).Valid := by
  have slice : scratchRegion entry = regionSlice (stackRegion entry) 0 56 := by
    change (⟨savedBase entry, 56⟩ : Region) = ⟨savedBase entry + 0#64, 56⟩
    rw [BitVec.add_zero]
  rw [slice]
  exact regionSlice_valid _ _ _ (multiply_frame_valid (c := c) sp) (by change 0 + 56 ≤ 64; decide)

theorem multiply_spill_apart {base : Val} (c : Invocation fast base) {entry : Cpu}
    (sp : entry.regs.get .rsp = c.cpu.regs.get .rsp - 160#64) (slot : Slot) (tracked : slot.tracked) :
    (scratchRegion entry).Disjoint (slot.area (layout c.cpu)) :=
  fun p hit => nestedFrame_apart_slot c slot tracked p
    ⟨multiply_frame_inside sp p (spill_within entry p hit.1), hit.2⟩

theorem keep_mul_operand {base : Val} (c : Invocation fast base) {entry : Cpu}
    (sp : entry.regs.get .rsp = c.cpu.regs.get .rsp - 160#64) (slot : Slot) (tracked : slot.tracked) :
    readLimbs (afterSave entry).mem (slot.area (layout c.cpu)).base =
      readLimbs entry.mem (slot.area (layout c.cpu)).base :=
  limbs_kept _ _ _ (slot_valid (valid_layout c) slot tracked) (by rw [slot_bytes])
    (spill_keeps entry (spill_valid (c := c) sp) _ (multiply_spill_apart c sp slot tracked))

theorem multiply_inputs {base : Val} {c : Invocation fast base} {site : Site} {before entry : Cpu}
    (kind : site.operation = .multiply) (regs : ChildRegisters fast site base c.cpu before entry)
    (ctx : CallContext c entry)
    (rightBound : (readLimbs entry.mem ((rightSlot site).area (layout c.cpu)).base).value <
      Crypto.BlsFpNeg.modulus) : MulInputs fast entry (codeBase fast base .multiply) := by
  have args := mul_pointers kind regs
  have pc : entry.rip = codeBase fast base .multiply := by rw [regs.pc, target_image, kind]
  have valid := spill_valid (c := c) args.stack
  have apart : (scratchRegion entry).Disjoint (pool fast base) := by
    intro p hit
    exact c.noConstantsWrite _ (.inr (nestedFrame_inside c _
      (multiply_frame_inside args.stack p (spill_within _ _ hit.1)))) (.inr (.inr (.inl hit.2)))
  have same := limbs_kept entry.mem (afterSave entry).mem (pool fast base) c.readPool.extent
    (by cases fast <;> change 48 ≤ 56 <;> decide) (spill_keeps entry valid _ apart)
  have word := read_word_of_agreement entry.mem (afterSave entry).mem (pool fast base)
    c.readPool.extent (spill_keeps entry valid _ apart) 48 (by cases fast <;> change 48 + 8 ≤ 56 <;> decide)
  have right : (readLimbs (afterSave entry).mem (entry.regs.get .rsi)).value < Crypto.BlsFpNeg.modulus := by
    rw [args.right, keep_mul_operand c args.stack _ (tracked_source site _ (mul_slots site kind).2)]
    exact rightBound
  cases fast with
  | false =>
    refine ⟨regs.live, pc, ?_, ?_, ?_⟩
    · change readLimbs (afterSave entry).mem (codeBase false base .multiply + BitVec.ofNat 64 (mulPoolOffset false)) = _
      rw [← pool_base]
      exact same.trans ctx.modulus
    · have inverse := word.trans ctx.inverse
      rw [pool_base, BitVec.add_assoc, ← BitVec.ofNat_add] at inverse
      exact inverse
    · simpa only [Crypto.BlsFpMul.X86_64.StandardCall.pack_words] using right
  | true =>
    refine ⟨regs.live, pc, ?_, ?_, ?_⟩
    · change readLimbs (Crypto.BlsFpMul.X86_64.ADX.afterSave entry).mem (codeBase true base .multiply + BitVec.ofNat 64 (mulPoolOffset true)) = _
      rw [adx_afterSave, ← pool_base]
      exact same.trans ctx.modulus
    · have inverse := word.trans ctx.inverse
      rw [pool_base, BitVec.add_assoc, ← BitVec.ofNat_add] at inverse
      exact inverse
    · simpa only [Crypto.BlsFpMul.X86_64.ADX.pack_words, adx_afterSave] using right

end Crypto.BlsFp2Inverse.X86_64
