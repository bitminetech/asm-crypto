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

namespace Add

open Crypto.BlsFpAdd.X86_64.Standard
open Crypto.ChaCha20.X86_64 (execute)

theorem ready_of_stage {adx : Bool} {base : Val} {c : Invocation adx base}
    {s : Cpu} {events : List Event} (prefixRun : LinkedReplay (linkedFamily adx base) c.clipped c.cpu events s)
    (image : FieldImage c) (stage : AtField c (9 : Fin 10) s)
    (left : fieldValue (byteView s.mem) ((fieldOperands 9).1.value base s) < modulus)
    (right : fieldValue (byteView s.mem) ((fieldOperands 9).2.1.value base s) < modulus) :
    let child := fieldEntry adx 9 s
    Ready base c.clipped child ∧ FieldPlacement c.clipped child ∧ FieldEntry adx 9 base s child ∧
    LinkedReplay (linkedFamily adx base) c.clipped s (fieldSetupEvents adx 9 s) child := by
  obtain ⟨setup,entry,placement⟩ := field_setup c stage (c.image_after prefixRun .wrapper) image.beta
  let child := fieldEntry adx 9 s
  have after := prefixRun.append setup
  have pool (p : Val) (inside : (addPool base).Contains p) : literalAt adx base p :=
    .inr (.inr (.inr (.inl inside)))
  have constants := c.literal_words after image.add pool (by change 48 ≤ 48; decide)
  have atAdd : child.rip = addBase base := entry.pc.trans (if_pos rfl)
  obtain ⟨_,_,_,_,mem,_,pc⟩ := prefix_effect child entry.live
  have atPool : constantAddr (execute entryMoves child) = (addPool base).base := by
    unfold constantAddr
    rw [pc,atAdd]
    change addBase base + 12#64 + 180#64 = addBase base + 192#64
    bv_omega
  have modWords : memoryWords child (constantAddr (execute entryMoves child)) = modulusWords := by
    rw [atPool]
    have agreement := words_view child (addPool base).base
    exact agreement.trans (constants.trans image.addModulus)
  have inRangeL : (memoryWords child (child.regs.get .rdi)).value < modulus := by
    rw [words_view]
    change fieldValue (byteView child.mem) (child.regs.get .rdi) < _
    rw [call_operand entry placement _ placement.leftValid placement.leftApart,entry.left]
    exact left
  have inRangeR : (memoryWords child (child.regs.get .rsi)).value < modulus := by
    rw [words_view]
    change fieldValue (byteView child.mem) (child.regs.get .rsi) < _
    rw [call_operand entry placement _ placement.rightValid placement.rightApart,entry.right]
    exact right
  have shape : Region.mk (constantAddr (execute entryMoves child)) 48 = addPool base := by
    rw [atPool]
    rfl
  have ready := boundary_of_entry placement entry.live inRangeL inRangeR modWords (shape.symm ▸ image.add)
    (shape.symm ▸ output_literal_disjoint stage entry _ pool)
  exact ⟨of_parent c placement image.add atAdd entry.live ready (c.image_after after .add),
    placement,entry,setup⟩

#print axioms ready_of_stage

end Add

def mulCount : Bool → Nat
  | false => Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length
  | true => Crypto.BlsFpMul.X86_64.ADX.stagedCode.length

def addCount : Nat := Crypto.BlsFpAdd.X86_64.Standard.fullCode.length

@[simp] theorem field_setup_count (adx : Bool) (site : Fin 10) (s : Cpu) :
    (fieldSetupEvents adx site s).length = 4 := by
  fin_cases site <;> simp [fieldSetupEvents,fieldSetup]

theorem run_mul_pair {adx : Bool} {base : Val} {a b : Invocation adx base} {site : Fin 10}
    {s t : Cpu} {ea eb : List Event}
    (pa : LinkedReplay (linkedFamily adx base) a.clipped a.cpu ea s)
    (pb : LinkedReplay (linkedFamily adx base) b.clipped b.cpu eb t)
    (imageA : FieldImage a) (imageB : FieldImage b) (stageA : AtField a site s) (stageB : AtField b site t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (point : s.regs.get .rbx = t.regs.get .rbx)
    (mulSite : site ≠ 9) (left : fieldValue (byteView s.mem) ((fieldOperands site).2.1.value base s) < modulus)
    (right : fieldValue (byteView t.mem) ((fieldOperands site).2.1.value base t) < modulus) :
    ∃ x y trace, LinkedReplay (linkedFamily adx base) a.clipped s trace x ∧
      LinkedReplay (linkedFamily adx base) b.clipped t trace y ∧
      WrapperFieldEffect a site .mul s x ∧ WrapperFieldEffect b site .mul t y ∧ trace.length = 4 + mulCount adx := by
  have sameSetup := field_setup_public stageA stageB stack
  cases adx
  · obtain ⟨readyA,placeA,enterA,callerA⟩ := StandardMul.ready_of_stage pa imageA stageA mulSite left
    obtain ⟨readyB,placeB,enterB,callerB⟩ := StandardMul.ready_of_stage pb imageB stageB mulSite right
    have same := field_input_public enterA enterB stack point
    obtain ⟨_,_,_,calleeA,calleeB,nativeA,nativeB,count⟩ :=
      StandardMul.retire_pair readyA readyB ⟨same.stack,same.result,same.left,same.right⟩
    exact ⟨_,_,_,callerA.append calleeA,sameSetup.symm ▸ callerB.append calleeB,
      wrapper_field_effect stageA enterA placeA (StandardMul.retirement placeA nativeA),
      wrapper_field_effect stageB enterB placeB (StandardMul.retirement placeB nativeB),by simp [count,mulCount]⟩
  · obtain ⟨readyA,placeA,enterA,callerA⟩ := ADXMul.ready_of_stage pa imageA stageA mulSite left
    obtain ⟨readyB,placeB,enterB,callerB⟩ := ADXMul.ready_of_stage pb imageB stageB mulSite right
    have same := field_input_public enterA enterB stack point
    obtain ⟨_,_,_,calleeA,calleeB,nativeA,nativeB,count⟩ :=
      ADXMul.retire_pair readyA readyB ⟨same.stack,same.result,same.left,same.right⟩
    exact ⟨_,_,_,callerA.append calleeA,sameSetup.symm ▸ callerB.append calleeB,
      wrapper_field_effect stageA enterA placeA (ADXMul.retirement placeA nativeA),
      wrapper_field_effect stageB enterB placeB (ADXMul.retirement placeB nativeB),by simp [count,mulCount]⟩

theorem run_add_pair {adx : Bool} {base : Val} {a b : Invocation adx base}
    {s t : Cpu} {ea eb : List Event}
    (pa : LinkedReplay (linkedFamily adx base) a.clipped a.cpu ea s)
    (pb : LinkedReplay (linkedFamily adx base) b.clipped b.cpu eb t)
    (ia : FieldImage a) (ib : FieldImage b) (sa : AtField a (9 : Fin 10) s) (sb : AtField b (9 : Fin 10) t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (point : s.regs.get .rbx = t.regs.get .rbx)
    (la : fieldValue (byteView s.mem) ((fieldOperands 9).1.value base s) < modulus)
    (ra : fieldValue (byteView s.mem) ((fieldOperands 9).2.1.value base s) < modulus)
    (lb : fieldValue (byteView t.mem) ((fieldOperands 9).1.value base t) < modulus)
    (rb : fieldValue (byteView t.mem) ((fieldOperands 9).2.1.value base t) < modulus) :
    ∃ x y trace, LinkedReplay (linkedFamily adx base) a.clipped s trace x ∧
      LinkedReplay (linkedFamily adx base) b.clipped t trace y ∧
      WrapperFieldEffect a 9 .add s x ∧ WrapperFieldEffect b 9 .add t y ∧ trace.length = 4 + addCount := by
  obtain ⟨readyA,placeA,enterA,callerA⟩ := Add.ready_of_stage pa ia sa la ra
  obtain ⟨readyB,placeB,enterB,callerB⟩ := Add.ready_of_stage pb ib sb lb rb
  obtain ⟨_,calleeA,calleeB,_,_,count⟩ := Add.retire_pair readyA readyB (field_input_public enterA enterB stack point)
  have same := field_setup_public sa sb stack
  exact ⟨_,_,_,callerA.append calleeA,same.symm ▸ callerB.append calleeB,
    wrapper_field_effect sa enterA placeA (Add.retirement placeA enterA.live readyA.boundary),
    wrapper_field_effect sb enterB placeB (Add.retirement placeB enterB.live readyB.boundary),by simp [count,addCount]⟩

#print axioms run_mul_pair
#print axioms run_add_pair

end Crypto.BlsG1InSubgroup.X86_64
