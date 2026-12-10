import Proofs.BlsFpSignBit.ARMStandardPrepared
import Proofs.BlsFpCanonical.ARMStandardResult

namespace Crypto.BlsFpSignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg.ARM64 (readWords)

def scratchRegion (s : State) : Region := ⟨locals s, 48⟩

private theorem scratch_address (s : State) : (scratchRegion s).base = (stackRegion s).base + 176#64 := by
  simp only [scratchRegion, locals, stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem scratch_numeric {base : Word} (c : Invocation base) :
    (scratchRegion c.cpu).base.toNat = (stackRegion c.cpu).base.toNat + 176 := by
  rw [scratch_address, BitVec.toNat_add]
  have valid := c.stackValid
  change (stackRegion c.cpu).base.toNat + 320 ≤ 2 ^ 64 at valid
  rw [Nat.mod_eq_of_lt (by change (stackRegion c.cpu).base.toNat + 176 < 2 ^ 64; omega)]
  rfl

private theorem scratch_valid {base : Word} (c : Invocation base) : (scratchRegion c.cpu).Valid := by
  unfold Region.Valid
  rw [scratch_numeric c]
  have valid := c.stackValid
  change (stackRegion c.cpu).base.toNat + 320 ≤ 2 ^ 64 at valid
  change (stackRegion c.cpu).base.toNat + 176 + 48 ≤ 2 ^ 64
  omega

private theorem scratch_in_stack {base : Word} (c : Invocation base) (p : Word)
    (inScratch : (scratchRegion c.cpu).Contains p) : (stackRegion c.cpu).Contains p := by
  unfold Region.Contains at inScratch ⊢
  rw [scratch_numeric c] at inScratch
  change _ ∧ p.toNat < (stackRegion c.cpu).base.toNat + 176 + 48 at inScratch
  change _ ∧ p.toNat < (stackRegion c.cpu).base.toNat + 320
  omega

private theorem nested_stack {base : Word} (c : Invocation base) :
    Crypto.BlsFpCanonical.ARM64.StandardCall.stackRegion (called c.cpu) = ⟨(stackRegion c.cpu).base, 176⟩ := by
  unfold Crypto.BlsFpCanonical.ARM64.StandardCall.stackRegion
  rw [c.call_facts.stack, locals, BitVec.sub_sub]
  rfl

private theorem nested_in_stack {base : Word} (c : Invocation base) (p : Word)
    (inside : (Crypto.BlsFpCanonical.ARM64.StandardCall.stackRegion (called c.cpu)).Contains p) : (stackRegion c.cpu).Contains p := by
  rw [nested_stack c] at inside
  have before : p.toNat < (stackRegion c.cpu).base.toNat + 176 := inside.2
  change (stackRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 320
  exact ⟨inside.1, by omega⟩

private theorem nested_valid {base : Word} (c : Invocation base) :
    (Crypto.BlsFpCanonical.ARM64.StandardCall.stackRegion (called c.cpu)).Valid := by
  rw [nested_stack c]
  have valid := c.stackValid
  change (stackRegion c.cpu).base.toNat + 320 ≤ 2 ^ 64 at valid
  change (stackRegion c.cpu).base.toNat + 176 ≤ 2 ^ 64
  omega

private theorem nested_scratch_disjoint {base : Word} (c : Invocation base) :
    (Crypto.BlsFpCanonical.ARM64.StandardCall.stackRegion (called c.cpu)).Disjoint (scratchRegion c.cpu) := by
  intro p ⟨a, b⟩
  rw [nested_stack c] at a
  unfold Region.Contains at a b
  rw [scratch_numeric c] at b
  exact (Nat.not_le_of_gt a.2) b.1

private theorem nested_align {base : Word} (c : Invocation base) : (called c.cpu).sp &&& 15#64 = 0#64 := by
  rw [c.call_facts.stack, locals]
  exact stack_aligned_sub c.cpu.sp 144#64 (beq_iff_eq.mp c.stackAligned) (by decide)

private theorem input_pointer {base : Word} (c : Invocation base) :
    Crypto.BlsFpCanonical.ARM64.StandardCall.inputRegion (called c.cpu) = inputRegion c.cpu := by
  unfold Crypto.BlsFpCanonical.ARM64.StandardCall.inputRegion
  rw [c.call_facts.input]
  rfl

private theorem output_pointer {base : Word} (c : Invocation base) :
    Crypto.BlsFpCanonical.ARM64.StandardCall.outputRegion (called c.cpu) = scratchRegion c.cpu := by
  unfold Crypto.BlsFpCanonical.ARM64.StandardCall.outputRegion
  rw [c.call_facts.destination]
  rfl

private theorem nested_return_aligned {base : Word} (c : Invocation base) :
    ((called c.cpu).readReg64 .lr).toNat % 4 = 0 := by
  have aligned : base.toNat % 4 = 0 := (codeLoaded_iff.mp c.image).1
  rw [c.call_facts.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, aligned]
  rfl

private theorem scratch_aligned {base : Word} (c : Invocation base) : (scratchRegion c.cpu).base.toNat % 8 = 0 := by
  have aligned := congrArg BitVec.toNat (nested_align c)
  rw [BitVec.toNat_and, c.call_facts.stack] at aligned
  change (scratchRegion c.cpu).base.toNat &&& (2 ^ 4 - 1) = 0 at aligned
  rw [Nat.and_two_pow_sub_one_eq_mod] at aligned
  omega

def Invocation.child {base : Word} (c : Invocation base) : Crypto.BlsFpCanonical.ARM64.StandardCall.Invocation (canonicalBase base) where
  cpu := called c.cpu
  live := c.call_facts.live
  pc := c.call_facts.pc
  image := c.preserves_code c.canonicalImage
  multiplyImage := c.preserves_code c.multiplyImage
  stackAligned := beq_iff_eq.mpr (nested_align c)
  savedAligned := stack_aligned_sub _ 96#64 (nested_align c) (by decide)
  localAligned := stack_aligned_sub _ 144#64 (nested_align c) (by decide)
  leafAligned := stack_aligned_sub _ 176#64 (nested_align c) (by decide)
  returnAligned := nested_return_aligned c
  inputAligned := by rw [input_pointer]; exact c.inputAligned
  outputAligned := by rw [output_pointer]; exact scratch_aligned c
  constantAligned := c.childConstantAligned
  codeValid := c.canonicalValid
  stackValid := nested_valid c
  inputValid := by rw [input_pointer]; exact c.inputValid
  outputValid := by rw [output_pointer]; exact scratch_valid c
  multiplyValid := c.multiplyValid
  constantsValid := c.childConstantsValid
  stackInput := by rw [input_pointer]; exact fun p ⟨a, b⟩ => c.stackInput p ⟨nested_in_stack c p a, b⟩
  stackOutput := by rw [output_pointer]; exact nested_scratch_disjoint c
  stackCode := fun p ⟨a, b⟩ => c.stackCanonical p ⟨nested_in_stack c p a, b⟩
  stackMultiply := fun p ⟨a, b⟩ => c.stackMultiply p ⟨nested_in_stack c p a, b⟩
  stackConstants := fun p ⟨a, b⟩ => c.stackChildConstants p ⟨nested_in_stack c p a, b⟩
  outputCode := by rw [output_pointer]; exact fun p ⟨a, b⟩ => c.stackCanonical p ⟨scratch_in_stack c p a, b⟩
  outputMultiply := by rw [output_pointer]; exact fun p ⟨a, b⟩ => c.stackMultiply p ⟨scratch_in_stack c p a, b⟩
  outputConstants := by rw [output_pointer]; exact fun p ⟨a, b⟩ => c.stackChildConstants p ⟨scratch_in_stack c p a, b⟩
  readInput := by rw [input_pointer]; exact fun p h => c.call_facts.read (c.readInput p h)
  readConstants := fun p h => c.call_facts.read (c.readChildConstants p h)
  readStack := fun p h => c.call_facts.read (c.readStack p (nested_in_stack c p h))
  writeStack := fun p h => c.call_facts.write (c.writeStack p (nested_in_stack c p h))
  writeOutput := by rw [output_pointer]; exact fun p h => c.call_facts.write (c.writeStack p (scratch_in_stack c p h))
  disjoint := by
    rw [output_pointer, input_pointer]
    intro p h
    exact c.stackInput p ⟨scratch_in_stack c p h.1, h.2⟩
  inputCanonical := by
    rw [input_pointer, c.call_facts.readBlock _ c.inputValid c.stackInput (by change 48 ≤ 48; decide)]
    exact c.inputCanonical
  constantsMatch := (c.call_facts.readBlock _ c.childConstantsValid c.stackChildConstants (by change 48 ≤ 56; decide)).trans c.childConstantsMatch
  inverseMatch := (c.call_facts.readWord _ c.childConstantsValid c.stackChildConstants 48 (by change 48 + 8 ≤ 56; decide)).trans c.childInverseMatch

end Crypto.BlsFpSignBit.ARM64.StandardCall
