import Proofs.BlsG2Uncompress.X86Preserved

set_option maxRecDepth 25000
set_option maxHeartbeats 950000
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
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

variable {high : Bool} {u v : Cpu} {ev : List Event}


section
open Crypto.BlsFpFromBytes.StandardX86_64

structure StandardParserRoom (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  code : Crypto.X86_64.FieldReplay.loaded Crypto.BlsFpFromBytes.Standard.x86Instructions base cpu
  multiplyImage : Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyBase base) cpu
  stackAlign : (stack cpu).toNat % 16 = 8
  radixAlign : (radixRegion base).base.toNat % 8 = 0
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  parserAlign : (parserRegion base).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  stackValid : (wideStack cpu).Valid
  codeValid : (codeRegion base).Valid
  calleeValid : (multiplyCodeRegion base).Valid
  inputValid : (inputRegion cpu).Valid
  radixValid : (radixRegion base).Valid
  outputValid : (outputRegion cpu).Valid
  parserValid : (parserRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  stackRadix : (wideStack cpu).Disjoint (radixRegion base)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackParser : (wideStack cpu).Disjoint (parserRegion base)
  stackConstants : (wideStack cpu).Disjoint (constantsRegion base)
  stackCode : (wideStack cpu).Disjoint (codeRegion base)
  stackCallee : (wideStack cpu).Disjoint (multiplyCodeRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputCallee : (outputRegion cpu).Disjoint (multiplyCodeRegion base)
  outputParser : (outputRegion cpu).Disjoint (parserRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  codeRights : ∀ p, (codeRegion base).Contains p → X86.canonical p = true ∧ authority.executable p
  calleeRights : ∀ p, (multiplyCodeRegion base).Contains p → X86.canonical p = true ∧ authority.executable p
  outputRadix : (outputRegion cpu).Disjoint (radixRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  readRadix : ∀ p, (radixRegion base).Contains p → X86.canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → X86.canonical p = true ∧ authority.readable p
  readParser : ∀ p, (parserRegion base).Contains p → X86.canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → X86.canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → X86.canonical p = true ∧ authority.writable p
  radixImage : (readLimbs cpu.mem (radixRegion base).base).value = Crypto.BlsFpFromBytes.radixSquared
  parserImage : readLimbs cpu.mem (parserRegion base).base = modulusWords
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu (multiplyBase base) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu (multiplyBase base) 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  wrapperFixed : Frozen authority (codeRegion base)
  multiplyFixed : Frozen authority (multiplyCodeRegion base)
  radixFixed : Frozen authority (radixRegion base)
  parserFixed : Frozen authority (parserRegion base)
  constantsFixed : Frozen authority (constantsRegion base)

theorem StandardParserRoom.enter (h : StandardParserRoom base ra s) (pc : t.rip = base) (live : t.ms = none)
    (link : X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (first : t.regs.get .rdi = s.regs.get .rdi)
    (second : t.regs.get .rsi = s.regs.get .rsi) (st : Preserved ra s t) :
    ParserReady false base ra t := by
  have stk : stack t = stack s := sp
  have wide : wideStack t = wideStack s := by rw [wideStack, wideStack, stk]
  have own : ownedStack t = ownedStack s := by rw [ownedStack, ownedStack, wide]
  have input : inputRegion t = inputRegion s := by rw [inputRegion, inputRegion, first]
  have output : outputRegion t = outputRegion s := by rw [outputRegion, outputRegion, second]
  refine ⟨{
    cpu := t, authority := ra, pc := pc, live := live, returnCanonical := link
    code := st.code h.codeValid h.wrapperFixed h.code
    multiplyImage := st.code h.calleeValid h.multiplyFixed h.multiplyImage
    stackAlign := by rw [stk]; exact h.stackAlign
    radixAlign := h.radixAlign
    inputAlign := by rw [input]; exact h.inputAlign
    parserAlign := h.parserAlign
    outputAlign := by rw [output]; exact h.outputAlign
    constantsAlign := h.constantsAlign
    stackValid := by rw [wide]; exact h.stackValid
    codeValid := h.codeValid
    calleeValid := h.calleeValid
    inputValid := by rw [input]; exact h.inputValid
    radixValid := h.radixValid
    outputValid := by rw [output]; exact h.outputValid
    parserValid := h.parserValid
    constantsValid := h.constantsValid
    stackInput := by rw [wide, input]; exact h.stackInput
    outputInput := by rw [input, output]; exact h.outputInput
    stackRadix := by rw [wide]; exact h.stackRadix
    stackOutput := by rw [wide, output]; exact h.stackOutput
    stackParser := by rw [wide]; exact h.stackParser
    stackConstants := by rw [wide]; exact h.stackConstants
    stackCode := by rw [wide]; exact h.stackCode
    stackCallee := by rw [wide]; exact h.stackCallee
    outputCode := by rw [output]; exact h.outputCode
    outputCallee := by rw [output]; exact h.outputCallee
    outputParser := by rw [output]; exact h.outputParser
    outputConstants := by rw [output]; exact h.outputConstants
    codeRights := h.codeRights
    calleeRights := h.calleeRights
    outputRadix := by rw [output]; exact h.outputRadix
    readInput := by rw [input]; exact h.readInput
    readRadix := h.readRadix
    readConstants := h.readConstants
    readParser := h.readParser
    readStack := by rw [wide]; exact h.readStack
    writeStack := by rw [own]; exact h.writeStack
    writeOutput := by rw [output]; exact h.writeOutput

    radixImage := by rw [st.limbs _ h.radixValid h.radixFixed (by exact Nat.le_refl _)]; exact h.radixImage
    parserImage := (st.limbs _ h.parserValid h.parserFixed (by exact Nat.le_refl _)).trans h.parserImage
    modulusImage := (st.limbs _ h.constantsValid h.constantsFixed (by change 48 ≤ 56; decide)).trans h.modulusImage
    inverseImage := ?_ }, rfl, rfl⟩
  have k := st.word _ h.constantsValid h.constantsFixed 48 (by change 48+8 ≤ 56; decide)
  rw [← h.inverseImage]
  simpa only [constantsRegion, Crypto.BlsFpMul.X86_64.StandardCall.constantWord, Crypto.BlsFpMul.X86_64.StandardCall.poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add] using k

end

section
open Crypto.BlsFpFromBytes.StandardADXX86_64

structure ADXParserRoom (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  code : Crypto.X86_64.FieldReplay.loaded Crypto.BlsFpFromBytes.StandardAccelerated.x86Instructions base cpu
  multiplyImage : Crypto.BlsFpMul.X86_64.ADX.loaded (multiplyBase base) cpu
  stackAlign : (stack cpu).toNat % 16 = 8
  radixAlign : (radixRegion base).base.toNat % 8 = 0
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  parserAlign : (parserRegion base).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  stackValid : (wideStack cpu).Valid
  codeValid : (codeRegion base).Valid
  calleeValid : (multiplyCodeRegion base).Valid
  inputValid : (inputRegion cpu).Valid
  radixValid : (radixRegion base).Valid
  outputValid : (outputRegion cpu).Valid
  parserValid : (parserRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  stackRadix : (wideStack cpu).Disjoint (radixRegion base)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackParser : (wideStack cpu).Disjoint (parserRegion base)
  stackConstants : (wideStack cpu).Disjoint (constantsRegion base)
  stackCode : (wideStack cpu).Disjoint (codeRegion base)
  stackCallee : (wideStack cpu).Disjoint (multiplyCodeRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputCallee : (outputRegion cpu).Disjoint (multiplyCodeRegion base)
  outputParser : (outputRegion cpu).Disjoint (parserRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  codeRights : ∀ p, (codeRegion base).Contains p → X86.canonical p = true ∧ authority.executable p
  calleeRights : ∀ p, (multiplyCodeRegion base).Contains p → X86.canonical p = true ∧ authority.executable p
  outputRadix : (outputRegion cpu).Disjoint (radixRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  readRadix : ∀ p, (radixRegion base).Contains p → X86.canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → X86.canonical p = true ∧ authority.readable p
  readParser : ∀ p, (parserRegion base).Contains p → X86.canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → X86.canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → X86.canonical p = true ∧ authority.writable p
  radixImage : (readLimbs cpu.mem (radixRegion base).base).value = Crypto.BlsFpFromBytes.radixSquared
  parserImage : readLimbs cpu.mem (parserRegion base).base = modulusWords
  modulusImage : Crypto.BlsFpMul.X86_64.ADX.modulusWords cpu (multiplyBase base) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.ADX.constantWord cpu (multiplyBase base) 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  wrapperFixed : Frozen authority (codeRegion base)
  multiplyFixed : Frozen authority (multiplyCodeRegion base)
  radixFixed : Frozen authority (radixRegion base)
  parserFixed : Frozen authority (parserRegion base)
  constantsFixed : Frozen authority (constantsRegion base)

theorem ADXParserRoom.enter (h : ADXParserRoom base ra s) (pc : t.rip = base) (live : t.ms = none)
    (link : X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (first : t.regs.get .rdi = s.regs.get .rdi)
    (second : t.regs.get .rsi = s.regs.get .rsi) (st : Preserved ra s t) :
    ParserReady true base ra t := by
  have stk : stack t = stack s := sp
  have wide : wideStack t = wideStack s := by rw [wideStack, wideStack, stk]
  have own : ownedStack t = ownedStack s := by rw [ownedStack, ownedStack, wide]
  have input : inputRegion t = inputRegion s := by rw [inputRegion, inputRegion, first]
  have output : outputRegion t = outputRegion s := by rw [outputRegion, outputRegion, second]
  refine ⟨{
    cpu := t, authority := ra, pc := pc, live := live, returnCanonical := link
    code := st.code h.codeValid h.wrapperFixed h.code
    multiplyImage := st.code h.calleeValid h.multiplyFixed h.multiplyImage
    stackAlign := by rw [stk]; exact h.stackAlign
    radixAlign := h.radixAlign
    inputAlign := by rw [input]; exact h.inputAlign
    parserAlign := h.parserAlign
    outputAlign := by rw [output]; exact h.outputAlign
    constantsAlign := h.constantsAlign
    stackValid := by rw [wide]; exact h.stackValid
    codeValid := h.codeValid
    calleeValid := h.calleeValid
    inputValid := by rw [input]; exact h.inputValid
    radixValid := h.radixValid
    outputValid := by rw [output]; exact h.outputValid
    parserValid := h.parserValid
    constantsValid := h.constantsValid
    stackInput := by rw [wide, input]; exact h.stackInput
    outputInput := by rw [input, output]; exact h.outputInput
    stackRadix := by rw [wide]; exact h.stackRadix
    stackOutput := by rw [wide, output]; exact h.stackOutput
    stackParser := by rw [wide]; exact h.stackParser
    stackConstants := by rw [wide]; exact h.stackConstants
    stackCode := by rw [wide]; exact h.stackCode
    stackCallee := by rw [wide]; exact h.stackCallee
    outputCode := by rw [output]; exact h.outputCode
    outputCallee := by rw [output]; exact h.outputCallee
    outputParser := by rw [output]; exact h.outputParser
    outputConstants := by rw [output]; exact h.outputConstants
    codeRights := h.codeRights
    calleeRights := h.calleeRights
    outputRadix := by rw [output]; exact h.outputRadix
    readInput := by rw [input]; exact h.readInput
    readRadix := h.readRadix
    readConstants := h.readConstants
    readParser := h.readParser
    readStack := by rw [wide]; exact h.readStack
    writeStack := by rw [own]; exact h.writeStack
    writeOutput := by rw [output]; exact h.writeOutput

    radixImage := by rw [st.limbs _ h.radixValid h.radixFixed (by exact Nat.le_refl _)]; exact h.radixImage
    parserImage := (st.limbs _ h.parserValid h.parserFixed (by exact Nat.le_refl _)).trans h.parserImage
    modulusImage := (st.limbs _ h.constantsValid h.constantsFixed (by change 48 ≤ 56; decide)).trans h.modulusImage
    inverseImage := ?_ }, rfl, rfl⟩
  have k := st.word _ h.constantsValid h.constantsFixed 48 (by change 48+8 ≤ 56; decide)
  rw [← h.inverseImage]
  simpa only [constantsRegion, Crypto.BlsFpMul.X86_64.ADX.constantWord, Crypto.BlsFpMul.X86_64.ADX.poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add] using k

end

def ParserRoom (fast : Bool) (base : Val) (ra : Authority) (a : Cpu) (high : Bool) : Prop :=
  if fast then ADXParserRoom (parserAddress fast base) ra (parserSlots a high)
  else StandardParserRoom (parserAddress fast base) ra (parserSlots a high)

theorem ParserEntry.ready (h : ParserEntry fast base high a s)
    (room : ParserRoom fast base ra a high) (st : Preserved ra a s)
    (canonicalLink : X86.canonical (parserLink base high) = true) :
    ParserReady fast (parserAddress fast base) ra s := by
  obtain ⟨sp, first, second⟩ := h.slots
  have link : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := by rw [h.link]; exact canonicalLink
  have before : Preserved ra (parserSlots a high) s := st
  cases fast with
  | false => exact StandardParserRoom.enter room h.pc h.live link sp first second before
  | true => exact ADXParserRoom.enter room h.pc h.live link sp first second before

#print axioms StandardParserRoom.enter
#print axioms ADXParserRoom.enter
#print axioms ParserEntry.ready

end Crypto.BlsG2Uncompress.X86_64
