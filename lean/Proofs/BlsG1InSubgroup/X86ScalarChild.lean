import Proofs.BlsG1InSubgroup.X86ScalarPlacement

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (pointRegion readPoint decode onCurve)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000

private theorem entry_target {adx again : Bool} {base : Val} {s child : Cpu}
    (entry : ScalarEntry adx again base s child) : child.rip = pointBase base := by
  cases adx <;> exact entry.pc

private theorem entry_return {adx again : Bool} {base : Val} (c : Invocation adx base)
    {s child : Cpu} (entry : ScalarEntry adx again base s child) :
    canonical (child.mem.readSize .q (child.regs.get .rsp)) = true := by
  have fits : ∀ adx again : Bool, scalarCallOffset again + 5 < byteLength (wrapperBytes adx) := by decide +kernel
  have rights := (c.code_rights .wrapper).code _ (fits adx again)
  rw [entry.link, BitVec.add_assoc, ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add]
  exact rights.1

private theorem entry_out_aligned {adx again : Bool} {base : Val} (c : Invocation adx base)
    {s child : Cpu} (entry : ScalarEntry adx again base s child)
    (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64) :
    (child.regs.get .rdx).toNat % 8 = 0 := by
  have aligned : (c.cpu.regs.get .rsp).toNat % 8 = 0 := by
    have m := Nat.mod_mod_of_dvd (c.cpu.regs.get .rsp).toNat (by decide : 8 ∣ 16)
    rw [c.stackAligned] at m
    exact m.symm
  have onStack : (s.regs.get .rsp).toNat % 8 = 0 := by
    rw [stack, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned]
    decide
  cases again
  · rw [entry.output]
    simp only [Bool.false_eq_true, if_false]
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, onStack]
    decide
  · rw [entry.output]
    exact onStack

namespace StandardScalar

open Crypto.BlsG1Mul.Standard.X86_64

structure ImageFacts (base : Val) (s : Cpu) : Prop where
  doublePoolValid : ∀ op, (Crypto.BlsG1Double.Standard.X86_64.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.doubleBase (pointBase base)) op).Valid
  addPoolValid : ∀ op, (Crypto.BlsG1Add.Standard.X86_64.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.addBase (pointBase base)) op).Valid
  oneValid : (Crypto.BlsG1Add.Standard.X86_64.oneRegion (Crypto.BlsG1Mul.Standard.X86_64.addBase (pointBase base))).Valid
  doubleModulus : ∀ op, readWords (byteView s.mem) (Crypto.BlsG1Double.Standard.X86_64.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.doubleBase (pointBase base)) op).base = modulusWords
  addModulus : ∀ op, readWords (byteView s.mem) (Crypto.BlsG1Add.Standard.X86_64.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.addBase (pointBase base)) op).base = modulusWords
  doubleInverse : s.mem.readSize .q ((Crypto.BlsG1Double.Standard.X86_64.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.doubleBase (pointBase base)) .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addInverse : s.mem.readSize .q ((Crypto.BlsG1Add.Standard.X86_64.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.addBase (pointBase base)) .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  one : (readWords (byteView s.mem) (Crypto.BlsG1Add.Standard.X86_64.oneRegion (Crypto.BlsG1Mul.Standard.X86_64.addBase (pointBase base))).base).value = 2^384 % modulus
  doubleTarget : canonical (Crypto.BlsG1Mul.Standard.X86_64.doubleBase (pointBase base)) = true
  addTarget : canonical (Crypto.BlsG1Mul.Standard.X86_64.addBase (pointBase base)) = true
  doubleCallee : ∀ stage ∈ Crypto.BlsG1Double.Standard.stages,
    canonical (Crypto.BlsG1Double.Standard.X86_64.callee (Crypto.BlsG1Mul.Standard.X86_64.doubleBase (pointBase base)) stage) = true
  doubleResume : ∀ off ∈ Crypto.BlsG1Double.StandardImage.x86Calls,
    canonical (Crypto.BlsG1Double.Standard.X86_64.resume (Crypto.BlsG1Mul.Standard.X86_64.doubleBase (pointBase base)) off) = true
  addCallee : ∀ stage ∈ Crypto.BlsG1Add.Standard.stages,
    canonical (Crypto.BlsG1Add.Standard.X86_64.callee (Crypto.BlsG1Mul.Standard.X86_64.addBase (pointBase base)) stage) = true
  addResume : ∀ off ∈ Crypto.BlsG1Add.StandardImage.x86Calls,
    canonical (Crypto.BlsG1Add.Standard.X86_64.resume (Crypto.BlsG1Mul.Standard.X86_64.addBase (pointBase base)) off) = true
  addDouble : canonical (Crypto.BlsG1Add.Standard.X86_64.Image.address (Crypto.BlsG1Mul.Standard.X86_64.addBase (pointBase base)) .double) = true
  addSelector : canonical (Crypto.BlsG1Add.Standard.X86_64.Image.address (Crypto.BlsG1Mul.Standard.X86_64.addBase (pointBase base)) .selector) = true
  doubleReturn : canonical (Crypto.BlsG1Add.Standard.X86_64.resume (Crypto.BlsG1Mul.Standard.X86_64.addBase (pointBase base)) 792) = true
  selectorReturn : canonical (Crypto.BlsG1Add.Standard.X86_64.resume (Crypto.BlsG1Mul.Standard.X86_64.addBase (pointBase base)) 806) = true

def of_parent {base : Val} (c : Invocation false base) {again : Bool} {s child : Cpu}
    (entry : ScalarEntry false again base s child)
    (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64)
    (point : s.regs.get .rbx = c.cpu.regs.get .rdi) (scalarExtent : (scalarLiteralRegion base).Valid)
    (code : ∀ i : Crypto.BlsG1Mul.Standard.X86_64.Image, loaded ((family (pointBase base)).bytes i) ((family (pointBase base)).address i) child)
    (image : ImageFacts base child)
    (input : Crypto.BlsG1Neg.Valid (readPoint (byteView child.mem) (child.regs.get .rdi)))
    (curve : onCurve (decode (readPoint (byteView child.mem) (child.regs.get .rdi)))) : Call (pointBase base) := by
  have p := scalar_placement c stack point scalarExtent entry
  have sameCode (v : Val) (h : Crypto.BlsG1Mul.Standard.X86_64.imageAt (pointBase base) v) : codeAt false base v := by
    obtain ⟨r,inside⟩ := h
    exact ⟨.scalarStandard r,inside⟩
  have sameLiteral (v : Val) (h : Crypto.BlsG1Mul.Standard.X86_64.literalAt (pointBase base) v) :
      X86_64.literalAt false base v := .inr (.inr (.inr (.inr h)))
  refine {
    cpu := child
    authority := c.clipped
    pc := entry_target entry
    live := entry.live
    loaded := code
    imageValid := fun r => c.codeValid (.scalarStandard r)
    codeAccess := fun r j h => (c.code_rights (.scalarStandard r)).code j h
    immutable := ?_
    doublePoolValid := image.doublePoolValid
    addPoolValid := image.addPoolValid
    oneValid := image.oneValid
    literalRead := fun v h => c.literal_read v (sameLiteral v h)
    doubleModulus := image.doubleModulus
    addModulus := image.addModulus
    doubleInverse := image.doubleInverse
    addInverse := image.addInverse
    one := image.one
    stackLinkValid := p.stackValid
    outputValid := p.outputValid
    pointValid := p.pointValid
    scalarValid := p.scalarValid
    stackOutput := p.stackOutput
    stackPoint := p.stackPoint
    stackScalar := p.stackScalar
    outputLink := p.outputLink
    outputPoint := p.outputPoint
    outputScalar := p.outputScalar
    stackRead := p.stackRead
    stackWrite := p.stackWrite
    readLink := p.linkRead
    readPoint := p.pointRead
    readScalar := p.scalarRead
    writeOutput := p.outputWrite
    alignedSP := scalar_stack_alignment (scalar_register_stack stack entry) c.stackAligned
    alignedOutput := entry_out_aligned c entry stack
    target := entry_return c entry
    doubleTarget := image.doubleTarget
    addTarget := image.addTarget
    doubleCallee := image.doubleCallee
    doubleResume := image.doubleResume
    addCallee := image.addCallee
    addResume := image.addResume
    addDouble := image.addDouble
    addSelector := image.addSelector
    doubleReturn := image.doubleReturn
    selectorReturn := image.selectorReturn
    canonicalInput := input
    curve := curve }
  intro addr keep written
  apply c.immutable addr (keep.imp (sameCode addr) (sameLiteral addr))
  rcases written with output | work
  · exact (p.outputWrite addr output).2.2
  · exact (p.stackWrite addr work).2.2

#print axioms of_parent
end StandardScalar

namespace ADXScalar

open Crypto.BlsG1Mul.Standard.X86_64.ADX

structure ImageFacts (base : Val) (s : Cpu) : Prop where
  doublePoolValid : ∀ op, (Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.ADX.doubleBase (pointBase base)) op).Valid
  addPoolValid : ∀ op, (Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.ADX.addBase (pointBase base)) op).Valid
  oneValid : (Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (Crypto.BlsG1Mul.Standard.X86_64.ADX.addBase (pointBase base))).Valid
  doubleModulus : ∀ op, readWords (byteView s.mem) (Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.ADX.doubleBase (pointBase base)) op).base = modulusWords
  addModulus : ∀ op, readWords (byteView s.mem) (Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.ADX.addBase (pointBase base)) op).base = modulusWords
  doubleInverse : s.mem.readSize .q ((Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.ADX.doubleBase (pointBase base)) .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addInverse : s.mem.readSize .q ((Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.ADX.addBase (pointBase base)) .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  one : (readWords (byteView s.mem) (Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (Crypto.BlsG1Mul.Standard.X86_64.ADX.addBase (pointBase base))).base).value = 2^384 % modulus
  doubleTarget : canonical (Crypto.BlsG1Mul.Standard.X86_64.ADX.doubleBase (pointBase base)) = true
  addTarget : canonical (Crypto.BlsG1Mul.Standard.X86_64.ADX.addBase (pointBase base)) = true
  doubleCallee : ∀ stage ∈ Crypto.BlsG1Double.Standard.stages,
    canonical (Crypto.BlsG1Double.Standard.X86_64.ADX.callee (Crypto.BlsG1Mul.Standard.X86_64.ADX.doubleBase (pointBase base)) stage) = true
  doubleResume : ∀ off ∈ Crypto.BlsG1Double.StandardImage.x86ADXCalls,
    canonical (Crypto.BlsG1Double.Standard.X86_64.ADX.resume (Crypto.BlsG1Mul.Standard.X86_64.ADX.doubleBase (pointBase base)) off) = true
  addCallee : ∀ stage ∈ Crypto.BlsG1Add.Standard.stages,
    canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.callee (Crypto.BlsG1Mul.Standard.X86_64.ADX.addBase (pointBase base)) stage) = true
  addResume : ∀ off ∈ Crypto.BlsG1Add.StandardImage.x86ADXCalls,
    canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (Crypto.BlsG1Mul.Standard.X86_64.ADX.addBase (pointBase base)) off) = true
  addDouble : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.Image.address (Crypto.BlsG1Mul.Standard.X86_64.ADX.addBase (pointBase base)) .double) = true
  addSelector : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.Image.address (Crypto.BlsG1Mul.Standard.X86_64.ADX.addBase (pointBase base)) .selector) = true
  doubleReturn : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (Crypto.BlsG1Mul.Standard.X86_64.ADX.addBase (pointBase base)) 792) = true
  selectorReturn : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (Crypto.BlsG1Mul.Standard.X86_64.ADX.addBase (pointBase base)) 806) = true

def of_parent {base : Val} (c : Invocation true base) {again : Bool} {s child : Cpu}
    (entry : ScalarEntry true again base s child)
    (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64)
    (point : s.regs.get .rbx = c.cpu.regs.get .rdi) (scalarExtent : (scalarLiteralRegion base).Valid)
    (code : ∀ i : Crypto.BlsG1Mul.Standard.X86_64.ADX.Image, loaded ((family (pointBase base)).bytes i) ((family (pointBase base)).address i) child)
    (image : ImageFacts base child)
    (input : Crypto.BlsG1Neg.Valid (readPoint (byteView child.mem) (child.regs.get .rdi)))
    (curve : onCurve (decode (readPoint (byteView child.mem) (child.regs.get .rdi)))) : Call (pointBase base) := by
  have p := scalar_placement c stack point scalarExtent entry
  have sameCode (v : Val) (h : Crypto.BlsG1Mul.Standard.X86_64.ADX.imageAt (pointBase base) v) : codeAt true base v := by
    obtain ⟨r,inside⟩ := h
    exact ⟨.scalarADX r,inside⟩
  have sameLiteral (v : Val) (h : Crypto.BlsG1Mul.Standard.X86_64.ADX.literalAt (pointBase base) v) :
      X86_64.literalAt true base v := .inr (.inr (.inr (.inr h)))
  refine {
    cpu := child
    authority := c.clipped
    pc := entry_target entry
    live := entry.live
    loaded := code
    imageValid := fun r => c.codeValid (.scalarADX r)
    codeAccess := fun r j h => (c.code_rights (.scalarADX r)).code j h
    immutable := ?_
    doublePoolValid := image.doublePoolValid
    addPoolValid := image.addPoolValid
    oneValid := image.oneValid
    literalRead := fun v h => c.literal_read v (sameLiteral v h)
    doubleModulus := image.doubleModulus
    addModulus := image.addModulus
    doubleInverse := image.doubleInverse
    addInverse := image.addInverse
    one := image.one
    stackLinkValid := p.stackValid
    outputValid := p.outputValid
    pointValid := p.pointValid
    scalarValid := p.scalarValid
    stackOutput := p.stackOutput
    stackPoint := p.stackPoint
    stackScalar := p.stackScalar
    outputLink := p.outputLink
    outputPoint := p.outputPoint
    outputScalar := p.outputScalar
    stackRead := p.stackRead
    stackWrite := p.stackWrite
    readLink := p.linkRead
    readPoint := p.pointRead
    readScalar := p.scalarRead
    writeOutput := p.outputWrite
    alignedSP := scalar_stack_alignment (scalar_register_stack stack entry) c.stackAligned
    alignedOutput := entry_out_aligned c entry stack
    target := entry_return c entry
    doubleTarget := image.doubleTarget
    addTarget := image.addTarget
    doubleCallee := image.doubleCallee
    doubleResume := image.doubleResume
    addCallee := image.addCallee
    addResume := image.addResume
    addDouble := image.addDouble
    addSelector := image.addSelector
    doubleReturn := image.doubleReturn
    selectorReturn := image.selectorReturn
    canonicalInput := input
    curve := curve }
  intro addr keep written
  apply c.immutable addr (keep.imp (sameCode addr) (sameLiteral addr))
  rcases written with output | work
  · exact (p.outputWrite addr output).2.2
  · exact (p.stackWrite addr work).2.2

#print axioms of_parent
end ADXScalar

end Crypto.BlsG1InSubgroup.X86_64
