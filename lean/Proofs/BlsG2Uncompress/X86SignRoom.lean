import Proofs.BlsG2Uncompress.X86SignPair

set_option maxRecDepth 25000
set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsG1Uncompress.X86_64 (parserAuthority parser_authority_scoped)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
variable {args trail : List Event} {y : Nat × Nat}

open Crypto.HMACSHA256 (regionSlice regionSlice_inside)

section
open Crypto.BlsFp2SignBit.X86_64.StandardCall

structure StandardSignRoom (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  images : ∀ r : Crypto.BlsFp2SignBit.X86_64.StandardCall.Image, loaded r.bytes (r.address base) cpu
  imageValid : ∀ r : Crypto.BlsFp2SignBit.X86_64.StandardCall.Image, (imageRegion base r).Valid
  stackValid : (wideStack cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  childConstantsValid : (childPool base).Valid
  constantsValid : (constantPool base).Valid
  stackAlign : (stack cpu).toNat % 16 = 8
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  childConstantAlign : (childPool base).base.toNat % 8 = 0
  constantAlign : (constantPool base).base.toNat % 8 = 0
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackChildConstants : (wideStack cpu).Disjoint (childPool base)
  stackConstants : (wideStack cpu).Disjoint (constantPool base)
  stackImages : ∀ r, (wideStack cpu).Disjoint (imageRegion base r)
  outputImages : ∀ r, (outputRegion cpu).Disjoint (imageRegion base r)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  outputChildConstants : (outputRegion cpu).Disjoint (childPool base)
  outputConstants : (outputRegion cpu).Disjoint (constantPool base)
  imageRights : ∀ r p, (imageRegion base r).Contains p → X86.canonical p = true ∧ authority.executable p
  readInput : ∀ p, (inputRegion cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  readChildConstants : ∀ p, (childPool base).Contains p → X86.canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantPool base).Contains p → X86.canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → X86.canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → X86.canonical p = true ∧ authority.writable p
  parentModulus : readLimbs cpu.mem (constantPool base).base = modulusWords
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (Crypto.BlsFpSignBit.X86_64.StandardCall.canonicalBase (signBase base))) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (Crypto.BlsFpSignBit.X86_64.StandardCall.canonicalBase (signBase base))) 48 =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  imageFixed : ∀ i, Frozen authority (imageRegion base i)
  parentFixed : Frozen authority (constantPool base)
  childFixed : Frozen authority (childPool base)

private theorem standard_stack_partition {base : Val} (c : AmbientInvocation base) {p : Val}
    (hp : (wideStack c.cpu).Contains p) :
    (ownedStack c.cpu).Contains p ∨ (linkRegion c.cpu).Contains p := by
  have fits := c.stackValid
  change (wideStack c.cpu).base.toNat + 352 ≤ 2 ^ 64 at fits
  have link : (linkRegion c.cpu).base = (wideStack c.cpu).base + 344#64 := by
    rfl
  have offset : ((wideStack c.cpu).base + 344#64).toNat = (wideStack c.cpu).base.toNat + 344 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
    · rfl
    · change (wideStack c.cpu).base.toNat + 344 < 2 ^ 64
      omega
  change (wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 352 at hp
  simp only [ownedStack, regionSlice, BitVec.add_zero]
  change ((wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 344) ∨
    ((linkRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (linkRegion c.cpu).base.toNat + 8)
  simp only [link, offset]
  omega

private theorem standard_owned_in_stack (s : Cpu) (valid : (wideStack s).Valid) {p : Val} (hp : (ownedStack s).Contains p) :
    (wideStack s).Contains p :=
  regionSlice_inside (wideStack s) 0 344 valid (by change 0 + 344 ≤ 352; decide) p hp

private def standard_clipped (c : AmbientInvocation base) : Invocation base :=
  { c with
    authority := standardSignRights base c.authority c.cpu
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩
    imageRights r p hp := ⟨(c.imageRights r p hp).1, (c.imageRights r p hp).2, ⟨r, hp⟩⟩
    codeReadOnly p exec write := by
      obtain ⟨r, code⟩ := exec.2
      rcases write.2 with frame | output
      · exact c.stackImages r p ⟨standard_owned_in_stack _ c.stackValid frame, code⟩
      · exact c.outputImages r p ⟨output, code⟩
    readInput p hp := ⟨(c.readInput p hp).1, (c.readInput p hp).2, .inl (.inr (.inr (.inr (.inl hp))))⟩
    readConstants p hp := ⟨(c.readConstants p hp).1, (c.readConstants p hp).2, .inl (.inr (.inl hp))⟩
    readChildConstants p hp := ⟨(c.readChildConstants p hp).1, (c.readChildConstants p hp).2, .inl (.inr (.inr (.inr (.inr hp))))⟩
    readStack p hp :=
      ⟨(c.readStack p hp).1, (c.readStack p hp).2,
        (standard_stack_partition c hp).elim (fun h => .inr (.inl h)) (fun h => .inl (.inr (.inr (.inl h))))⟩
    writeStack p hp := ⟨(c.writeStack p hp).1, (c.writeStack p hp).2, .inl hp⟩
    writeOutput p hp := ⟨(c.writeOutput p hp).1, (c.writeOutput p hp).2, .inr hp⟩ }

theorem StandardSignRoom.enter (h : StandardSignRoom a.rip ra a) (args : CallArgs a t)
    (live : t.ms = none) (st : Preserved ra a t)
    (link : X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true)
    (valid : BlsG2Neg.ValidCoordinate (signInput t)) : standardSignReady a.rip ra t := by
  have sp : stack t = stack a := args.sp
  have wide : wideStack t = wideStack a := by rw [wideStack, wideStack, sp]
  have own : ownedStack t = ownedStack a := by rw [ownedStack, ownedStack, wide]
  have src : inputRegion t = inputRegion a := by rw [inputRegion, inputRegion, args.first]
  have dst : outputRegion t = outputRegion a := by rw [outputRegion, outputRegion, args.second]
  have ok := coeffs_valid (x := readFp2 (byteView t.mem) (t.regs.get .rdi)) rfl valid
  have ready (c : AmbientInvocation a.rip) (auth : c.authority = ra) (cpu : c.cpu = t) :
      standardSignReady a.rip ra t := by
    subst ra t
    exact ⟨standard_clipped c, rfl, rfl⟩
  refine ready {
    cpu := t
    authority := ra
    pc := args.pc
    live := live
    images := fun i => st.code (h.imageValid i) (h.imageFixed i) (h.images i)
    imageValid := h.imageValid
    stackValid := by rw [wide]; exact h.stackValid
    inputValid := by rw [src]; exact h.inputValid
    outputValid := by rw [dst]; exact h.outputValid
    childConstantsValid := h.childConstantsValid
    constantsValid := h.constantsValid
    stackAlign := by rw [sp]; exact h.stackAlign
    inputAlign := by rw [src]; exact h.inputAlign
    outputAlign := by rw [dst]; exact h.outputAlign
    childConstantAlign := h.childConstantAlign
    constantAlign := h.constantAlign
    stackInput := by rw [wide, src]; exact h.stackInput
    stackOutput := by rw [wide, dst]; exact h.stackOutput
    stackChildConstants := by rw [wide]; exact h.stackChildConstants
    stackConstants := by rw [wide]; exact h.stackConstants
    stackImages := by rw [wide]; exact h.stackImages
    outputImages := by rw [dst]; exact h.outputImages
    outputInput := by rw [src, dst]; exact h.outputInput
    outputChildConstants := by rw [dst]; exact h.outputChildConstants
    outputConstants := by rw [dst]; exact h.outputConstants
    imageRights := h.imageRights
    readInput := by rw [src]; exact h.readInput
    readChildConstants := h.readChildConstants
    readConstants := h.readConstants
    readStack := by rw [wide]; exact h.readStack
    writeStack := by rw [own]; exact h.writeStack
    writeOutput := by rw [dst]; exact h.writeOutput
    returnCanonical := link
    lowCanonical := ?_
    highCanonical := ?_
    parentModulus := (st.limbs _ h.constantsValid h.parentFixed (by exact (by decide : 48 ≤ 56))).trans h.parentModulus
    modulusImage := (st.limbs _ h.childConstantsValid h.childFixed (by exact (by decide : 48 ≤ 56))).trans h.modulusImage
    inverseImage := ?_ } rfl rfl
  · simp only [Crypto.BlsFp2SignBit.X86_64.StandardCall.coefficient, regionSlice, Bool.false_eq_true, if_false, BitVec.add_zero, native_limbs]
    exact ok.1
  · simp only [Crypto.BlsFp2SignBit.X86_64.StandardCall.coefficient, regionSlice, if_true, native_limbs]
    exact ok.2
  · have k := st.word _ h.childConstantsValid h.childFixed 48 (by exact Nat.le_refl _)
    rw [← h.inverseImage]
    simpa only [childPool, Crypto.BlsFpSignBit.X86_64.StandardCall.childConstantsRegion,
      Crypto.BlsFpCanonical.X86_64.StandardCall.constantsRegion, Crypto.BlsFpMul.X86_64.StandardCall.constantWord,
      Crypto.BlsFpMul.X86_64.StandardCall.poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add] using k

end

section
open Crypto.BlsFp2SignBit.X86_64.ADX

structure ADXSignRoom (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  images : ∀ r : Crypto.BlsFp2SignBit.X86_64.ADX.Image, loaded r.bytes (r.address base) cpu
  imageValid : ∀ r : Crypto.BlsFp2SignBit.X86_64.ADX.Image, (imageRegion base r).Valid
  stackValid : (wideStack cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  childConstantsValid : (childPool base).Valid
  constantsValid : (constantPool base).Valid
  stackAlign : (stack cpu).toNat % 16 = 8
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  childConstantAlign : (childPool base).base.toNat % 8 = 0
  constantAlign : (constantPool base).base.toNat % 8 = 0
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackChildConstants : (wideStack cpu).Disjoint (childPool base)
  stackConstants : (wideStack cpu).Disjoint (constantPool base)
  stackImages : ∀ r, (wideStack cpu).Disjoint (imageRegion base r)
  outputImages : ∀ r, (outputRegion cpu).Disjoint (imageRegion base r)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  outputChildConstants : (outputRegion cpu).Disjoint (childPool base)
  outputConstants : (outputRegion cpu).Disjoint (constantPool base)
  imageRights : ∀ r p, (imageRegion base r).Contains p → X86.canonical p = true ∧ authority.executable p
  readInput : ∀ p, (inputRegion cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  readChildConstants : ∀ p, (childPool base).Contains p → X86.canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantPool base).Contains p → X86.canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → X86.canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → X86.canonical p = true ∧ authority.writable p
  parentModulus : readLimbs cpu.mem (constantPool base).base = modulusWords
  modulusImage : Crypto.BlsFpMul.X86_64.ADX.modulusWords cpu
    (Crypto.BlsFpCanonical.X86_64.ADX.multiplyBase (Crypto.BlsFpSignBit.X86_64.ADX.canonicalBase (signBase base))) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.ADX.constantWord cpu
    (Crypto.BlsFpCanonical.X86_64.ADX.multiplyBase (Crypto.BlsFpSignBit.X86_64.ADX.canonicalBase (signBase base))) 48 =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  imageFixed : ∀ i, Frozen authority (imageRegion base i)
  parentFixed : Frozen authority (constantPool base)
  childFixed : Frozen authority (childPool base)

private theorem adx_stack_partition {base : Val} (c : AmbientInvocation base) {p : Val}
    (hp : (wideStack c.cpu).Contains p) :
    (ownedStack c.cpu).Contains p ∨ (linkRegion c.cpu).Contains p := by
  have fits := c.stackValid
  change (wideStack c.cpu).base.toNat + 352 ≤ 2 ^ 64 at fits
  have link : (linkRegion c.cpu).base = (wideStack c.cpu).base + 344#64 := by
    rfl
  have offset : ((wideStack c.cpu).base + 344#64).toNat = (wideStack c.cpu).base.toNat + 344 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
    · rfl
    · change (wideStack c.cpu).base.toNat + 344 < 2 ^ 64
      omega
  change (wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 352 at hp
  simp only [ownedStack, regionSlice, BitVec.add_zero]
  change ((wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 344) ∨
    ((linkRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (linkRegion c.cpu).base.toNat + 8)
  simp only [link, offset]
  omega

private theorem adx_owned_in_stack (s : Cpu) (valid : (wideStack s).Valid) {p : Val} (hp : (ownedStack s).Contains p) :
    (wideStack s).Contains p :=
  regionSlice_inside (wideStack s) 0 344 valid (by change 0 + 344 ≤ 352; decide) p hp

private def adx_clipped (c : AmbientInvocation base) : Invocation base :=
  { c with
    authority := adxSignRights base c.authority c.cpu
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩
    imageRights r p hp := ⟨(c.imageRights r p hp).1, (c.imageRights r p hp).2, ⟨r, hp⟩⟩
    codeReadOnly p exec write := by
      obtain ⟨r, code⟩ := exec.2
      rcases write.2 with frame | output
      · exact c.stackImages r p ⟨adx_owned_in_stack _ c.stackValid frame, code⟩
      · exact c.outputImages r p ⟨output, code⟩
    readInput p hp := ⟨(c.readInput p hp).1, (c.readInput p hp).2, .inl (.inr (.inr (.inr (.inl hp))))⟩
    readConstants p hp := ⟨(c.readConstants p hp).1, (c.readConstants p hp).2, .inl (.inr (.inl hp))⟩
    readChildConstants p hp := ⟨(c.readChildConstants p hp).1, (c.readChildConstants p hp).2, .inl (.inr (.inr (.inr (.inr hp))))⟩
    readStack p hp :=
      ⟨(c.readStack p hp).1, (c.readStack p hp).2,
        (adx_stack_partition c hp).elim (fun h => .inr (.inl h)) (fun h => .inl (.inr (.inr (.inl h))))⟩
    writeStack p hp := ⟨(c.writeStack p hp).1, (c.writeStack p hp).2, .inl hp⟩
    writeOutput p hp := ⟨(c.writeOutput p hp).1, (c.writeOutput p hp).2, .inr hp⟩ }

theorem ADXSignRoom.enter (h : ADXSignRoom a.rip ra a) (args : CallArgs a t)
    (live : t.ms = none) (st : Preserved ra a t)
    (link : X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true)
    (valid : BlsG2Neg.ValidCoordinate (signInput t)) : adxSignReady a.rip ra t := by
  have sp : stack t = stack a := args.sp
  have wide : wideStack t = wideStack a := by rw [wideStack, wideStack, sp]
  have own : ownedStack t = ownedStack a := by rw [ownedStack, ownedStack, wide]
  have src : inputRegion t = inputRegion a := by rw [inputRegion, inputRegion, args.first]
  have dst : outputRegion t = outputRegion a := by rw [outputRegion, outputRegion, args.second]
  have ok := coeffs_valid (x := readFp2 (byteView t.mem) (t.regs.get .rdi)) rfl valid
  have ready (c : AmbientInvocation a.rip) (auth : c.authority = ra) (cpu : c.cpu = t) :
      adxSignReady a.rip ra t := by
    subst ra t
    exact ⟨adx_clipped c, rfl, rfl⟩
  refine ready {
    cpu := t
    authority := ra
    pc := args.pc
    live := live
    images := fun i => st.code (h.imageValid i) (h.imageFixed i) (h.images i)
    imageValid := h.imageValid
    stackValid := by rw [wide]; exact h.stackValid
    inputValid := by rw [src]; exact h.inputValid
    outputValid := by rw [dst]; exact h.outputValid
    childConstantsValid := h.childConstantsValid
    constantsValid := h.constantsValid
    stackAlign := by rw [sp]; exact h.stackAlign
    inputAlign := by rw [src]; exact h.inputAlign
    outputAlign := by rw [dst]; exact h.outputAlign
    childConstantAlign := h.childConstantAlign
    constantAlign := h.constantAlign
    stackInput := by rw [wide, src]; exact h.stackInput
    stackOutput := by rw [wide, dst]; exact h.stackOutput
    stackChildConstants := by rw [wide]; exact h.stackChildConstants
    stackConstants := by rw [wide]; exact h.stackConstants
    stackImages := by rw [wide]; exact h.stackImages
    outputImages := by rw [dst]; exact h.outputImages
    outputInput := by rw [src, dst]; exact h.outputInput
    outputChildConstants := by rw [dst]; exact h.outputChildConstants
    outputConstants := by rw [dst]; exact h.outputConstants
    imageRights := h.imageRights
    readInput := by rw [src]; exact h.readInput
    readChildConstants := h.readChildConstants
    readConstants := h.readConstants
    readStack := by rw [wide]; exact h.readStack
    writeStack := by rw [own]; exact h.writeStack
    writeOutput := by rw [dst]; exact h.writeOutput
    returnCanonical := link
    lowCanonical := ?_
    highCanonical := ?_
    parentModulus := (st.limbs _ h.constantsValid h.parentFixed (by exact (by decide : 48 ≤ 56))).trans h.parentModulus
    modulusImage := (st.limbs _ h.childConstantsValid h.childFixed (by exact (by decide : 48 ≤ 56))).trans h.modulusImage
    inverseImage := ?_ } rfl rfl
  · simp only [Crypto.BlsFp2SignBit.X86_64.ADX.coefficient, regionSlice, Bool.false_eq_true, if_false, BitVec.add_zero, native_limbs]
    exact ok.1
  · simp only [Crypto.BlsFp2SignBit.X86_64.ADX.coefficient, regionSlice, if_true, native_limbs]
    exact ok.2
  · have k := st.word _ h.childConstantsValid h.childFixed 48 (by exact Nat.le_refl _)
    rw [← h.inverseImage]
    simpa only [childPool, Crypto.BlsFpSignBit.X86_64.ADX.childConstantsRegion,
      Crypto.BlsFpCanonical.X86_64.ADX.constantsRegion, Crypto.BlsFpMul.X86_64.ADX.constantWord,
      Crypto.BlsFpMul.X86_64.ADX.poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add] using k

end

def SignRoom (fast : Bool) (base : Val) (ra : Authority) (a : Cpu) : Prop :=
  if fast then ADXSignRoom (CallSite.sign.target fast base) ra (callSlots fast base .sign a)
  else StandardSignRoom (CallSite.sign.target fast base) ra (callSlots fast base .sign a)

theorem Invoke.sign_ready (h : Invoke fast base .sign ra a s ev t)
    (room : SignRoom fast base ra a) (ok : BlsG2Neg.ValidCoordinate (signInput t)) :
    SignReady fast (CallSite.sign.target fast base) ra t := by
  cases fast
  · exact StandardSignRoom.enter (a := callSlots false base .sign a) room h.child.slots h.child.step.live h.kept h.link ok
  · exact ADXSignRoom.enter (a := callSlots true base .sign a) room h.child.slots h.child.step.live h.kept h.link ok

#print axioms StandardSignRoom.enter
#print axioms ADXSignRoom.enter
#print axioms Invoke.sign_ready

end Crypto.BlsG2Uncompress.X86_64
