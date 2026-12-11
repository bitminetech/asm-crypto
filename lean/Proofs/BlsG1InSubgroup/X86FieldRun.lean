import Proofs.BlsG1InSubgroup.X86FieldEffect

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Mul (fieldRegion fieldValue read_field_agree)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.BlsG1Double.Standard.X86_64 (words_view)

set_option maxRecDepth 16000

structure FieldImage {adx : Bool} {base : Val} (c : Invocation adx base) : Prop where
  beta : (betaRegion base).Valid
  mul : (mulPool adx base).Valid
  add : (addPool base).Valid
  mulModulus : readWords (byteView c.cpu.mem) (mulPool adx base).base = modulusWords
  mulInverse : c.cpu.mem.readSize .q ((mulPool adx base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addModulus : readWords (byteView c.cpu.mem) (addPool base).base = modulusWords

private theorem field_spill_pool {adx : Bool} {base : Val} {c : Invocation adx base} {site : Fin 10}
    {s child : Cpu} (stage : AtField c site s) (entry : FieldEntry adx site base s child)
    (r : Region) (image : ∀ p, r.Contains p → literalAt adx base p) :
    (fieldSpill child).Disjoint r := by
  intro p hit
  apply c.immutable p (.inr (image p hit.2))
  right
  have stackEq : fieldSpill child = slice (ownedStack c.cpu) 1824 64 := by
    have before := (field_stack stage.stack entry).1
    change fieldSpill child = _ at before
    simpa only [ownedStack, slice, BitVec.add_zero] using before
  have valid : (ownedStack c.cpu).Valid :=
    slice_valid _ _ _ c.stackValid (by change 2280 ≤ 2288; decide) (by decide)
  exact slice_inside _ _ _ valid (by change 1824+64 ≤ 2280; decide) (by decide) p (stackEq ▸ hit.1)

private theorem output_literal_disjoint {adx : Bool} {base : Val} {c : Invocation adx base} {site : Fin 10}
    {s child : Cpu} (stage : AtField c site s) (entry : FieldEntry adx site base s child)
    (r : Region) (image : ∀ p, r.Contains p → literalAt adx base p) :
    (outField child).Disjoint r := by
  intro p hit
  apply c.immutable p (.inr (image p hit.2))
  have outEq : outField child = (fieldOperands site).2.2.region base s := by
    simp [outField,FieldAddress.region,entry.result]
  have write := field_output_write c site stage.stack p (outEq ▸ hit.1)
  exact write.2.2

private theorem call_operand {adx : Bool} {base : Val} {site : Fin 10} {s child : Cpu} {a : Authority}
    (entry : FieldEntry adx site base s child) (placement : FieldPlacement a child) (p : Val)
    (valid : (fieldRegion p).Valid) (away : (fieldSpill child).Disjoint (fieldRegion p)) :
    fieldValue (byteView child.mem) p = fieldValue (byteView s.mem) p := by
  unfold fieldValue
  rw [read_field_agree _ valid (fun addr inside => entry.outside_link placement.linkValid addr
    (fun hit => away _ ⟨placement.link_inside _ hit,inside⟩))]

namespace StandardMul

open Crypto.BlsFpMul.X86_64.StandardCall

theorem ready_of_stage {base : Val} {c : Invocation false base} {site : Fin 10}
    {s : Cpu} {events : List Event} (prefixRun : LinkedReplay (linkedFamily false base) c.clipped c.cpu events s)
    (image : FieldImage c) (stage : AtField c site s) (mulSite : site ≠ 9)
    (bound : fieldValue (byteView s.mem) ((fieldOperands site).2.1.value base s) < modulus) :
    let child := fieldEntry false site s
    Ready base c.clipped child ∧ FieldPlacement c.clipped child ∧ FieldEntry false site base s child ∧
    LinkedReplay (linkedFamily false base) c.clipped s (fieldSetupEvents false site s) child := by
  obtain ⟨setup,entry,placement⟩ := field_setup c stage (c.image_after prefixRun .wrapper) image.beta
  let child := fieldEntry false site s
  have after := prefixRun.append setup
  have pool (p : Val) (inside : (mulPool false base).Contains p) : literalAt false base p :=
    .inr (.inr (.inl inside))
  have constants := c.literal_words after image.mul pool (by change 48 ≤ 56; decide)
  have inverse := c.literal_word after image.mul pool 48 (by change 56 ≤ 56; decide)
  have table : modulusWords child (mulBase base) = Crypto.BlsFpNeg.modulusWords := by
    have eq : modulusWords child (mulBase base) = readWords (byteView child.mem) (mulPool false base).base := by
      change memoryWords child (mulPool false base).base = _
      exact words_view _ _
    exact eq.trans (constants.trans image.mulModulus)
  have inv : constantWord child (mulBase base) 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse := by
    unfold constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change child.mem.readSize .q ((mulPool false base).base + 48#64) = _
    exact inverse.trans image.mulInverse
  have inRange : Crypto.Kzg.FrMul.pack (wordsAt child.mem (child.regs.get .rsi)) < modulus := by
    rw [pack_words]
    change (memoryWords child (child.regs.get .rsi)).value < _
    rw [words_view]
    change fieldValue (byteView child.mem) (child.regs.get .rsi) < _
    rw [call_operand entry placement _ placement.rightValid placement.rightApart]
    rwa [entry.right]
  have atMul : child.rip = mulBase base := entry.pc.trans (if_neg mulSite)
  have inputs := inputs_of_entry placement entry.live atMul image.mul (field_spill_pool stage entry _ pool)
    table inv inRange
  exact ⟨of_parent c placement image.mul inputs (c.image_after after .mulStandard),
    placement,entry,setup⟩

#print axioms ready_of_stage

end StandardMul

namespace ADXMul

open Crypto.BlsFpMul.X86_64.ADX

theorem ready_of_stage {base : Val} {c : Invocation true base} {site : Fin 10}
    {s : Cpu} {events : List Event} (prefixRun : LinkedReplay (linkedFamily true base) c.clipped c.cpu events s)
    (image : FieldImage c) (stage : AtField c site s) (mulSite : site ≠ 9)
    (bound : fieldValue (byteView s.mem) ((fieldOperands site).2.1.value base s) < modulus) :
    let child := fieldEntry true site s
    Ready base c.clipped child ∧ FieldPlacement c.clipped child ∧ FieldEntry true site base s child ∧
    LinkedReplay (linkedFamily true base) c.clipped s (fieldSetupEvents true site s) child := by
  obtain ⟨setup,entry,placement⟩ := field_setup c stage (c.image_after prefixRun .wrapper) image.beta
  let child := fieldEntry true site s
  have after := prefixRun.append setup
  have pool (p : Val) (inside : (mulPool true base).Contains p) : literalAt true base p :=
    .inr (.inr (.inl inside))
  have constants := c.literal_words after image.mul pool (by change 48 ≤ 56; decide)
  have inverse := c.literal_word after image.mul pool 48 (by change 56 ≤ 56; decide)
  have table : modulusWords child (mulBase base) = Crypto.BlsFpNeg.modulusWords := by
    have eq : modulusWords child (mulBase base) = readWords (byteView child.mem) (mulPool true base).base := by
      change memoryWords child (mulPool true base).base = _
      exact words_view _ _
    exact eq.trans (constants.trans image.mulModulus)
  have inv : constantWord child (mulBase base) 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse := by
    unfold constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change child.mem.readSize .q ((mulPool true base).base + 48#64) = _
    exact inverse.trans image.mulInverse
  have inRange : Crypto.Kzg.FrMul.pack (wordsAt child.mem (child.regs.get .rsi)) < modulus := by
    rw [pack_words]
    change (memoryWords child (child.regs.get .rsi)).value < _
    rw [words_view]
    change fieldValue (byteView child.mem) (child.regs.get .rsi) < _
    rw [call_operand entry placement _ placement.rightValid placement.rightApart]
    rwa [entry.right]
  have atMul : child.rip = mulBase base := entry.pc.trans (if_neg mulSite)
  have inputs := inputs_of_entry placement entry.live atMul image.mul (field_spill_pool stage entry _ pool)
    table inv inRange
  exact ⟨of_parent c placement image.mul inputs (c.image_after after .mulADX),
    placement,entry,setup⟩

#print axioms ready_of_stage

end ADXMul

end Crypto.BlsG1InSubgroup.X86_64
