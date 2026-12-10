import Proofs.BlsG1Uncompress.X86ADXParserAuthority
import Proofs.BlsFpFromBytes.X86StandardInvocation

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.StandardX86_64
open Crypto.BlsFpFromBytes.Standard

open Crypto.BlsFpCanonical.X86_64 (stack wideStack)
def standardParserCode (base : Val) (p : Val) : Prop :=
  (codeRegion base).Contains p ∨ (multiplyCodeRegion base).Contains p

theorem standard_parser_code_protected (base : Val) (s : Cpu) :
    ∀ p, standardParserCode base p → (scope base s).protected p := by
  intro p code
  rcases code with first | second
  · exact Or.inl (Or.inl first)
  · exact Or.inl (Or.inr (Or.inl second))

/-- Child code separation follows from its actual code, stack and output
    regions, without requiring global executable/writable separation. -/
theorem standard_parser_code_separate {base : Val} (s : Cpu)
    (stackCode : (wideStack s).Disjoint (codeRegion base))
    (stackCallee : (wideStack s).Disjoint (multiplyCodeRegion base))
    (outputCode : (outputRegion s).Disjoint (codeRegion base))
    (outputCallee : (outputRegion s).Disjoint (multiplyCodeRegion base)) :
    ∀ p, standardParserCode base p → ¬ (scope base s).exclusive p := by
  intro p code exclusive
  have ownedWide : (ownedStack s).Contains p → (wideStack s).Contains p := by
    intro owned
    change (wideStack s).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack s).base.toNat + 168 at owned
    change (wideStack s).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack s).base.toNat + 176
    omega
  rcases code with first | second <;> rcases exclusive with stack | output
  · exact stackCode p ⟨ownedWide stack, first⟩
  · exact outputCode p ⟨output, first⟩
  · exact stackCallee p ⟨ownedWide stack, second⟩
  · exact outputCallee p ⟨output, second⟩


open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)

/-- Concrete child geometry and caller grants. These facts do not require
    global W^X or global scoping of the caller authority. -/
structure StandardParserEntry (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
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
  codeRights : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  calleeRights : ∀ p, (multiplyCodeRegion base).Contains p → canonical p = true ∧ authority.executable p
  outputRadix : (outputRegion cpu).Disjoint (radixRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readRadix : ∀ p, (radixRegion base).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readParser : ∀ p, (parserRegion base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  radixImage : (readLimbs cpu.mem (radixRegion base).base).value = Crypto.BlsFpFromBytes.radixSquared
  parserImage : readLimbs cpu.mem (parserRegion base).base = modulusWords
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu (multiplyBase base) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu (multiplyBase base) 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def StandardParserEntry.childAuthority {base : Val} (c : StandardParserEntry base) : Authority :=
  parserAuthority c.authority (scope base c.cpu) (standardParserCode base)

/-- The parser-owned stack and linkage cover the full readable stack window. -/
theorem standard_parser_stack_protected (base : Val) (s : Cpu) (p : Val)
    (valid : (wideStack s).Valid) (inside : (wideStack s).Contains p) : (scope base s).protected p := by
  change (wideStack s).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack s).base.toNat + 176 at inside
  by_cases first : p.toNat < (wideStack s).base.toNat + 168
  · apply Or.inr; left
    change (wideStack s).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack s).base.toNat + 168
    omega
  · apply Or.inl; right; right; right; left
    change (stack s).toNat ≤ p.toNat ∧ p.toNat < (stack s).toNat + 8
    have address : (wideStack s).base + 168#64 = stack s := by
      change (stack s - 168#64) + 168#64 = stack s
      exact BitVec.sub_add_cancel _ _
    have limit : (wideStack s).base.toNat + 168 < 2 ^ 64 := by
      change (wideStack s).base.toNat + 176 ≤ 2 ^ 64 at valid
      omega
    have numerical : (stack s).toNat = (wideStack s).base.toNat + 168 := by
      rw [← address, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.mod_eq_of_lt limit]
    omega

/-- Construct the checked child invocation using only local geometry and
    the caller grants, restricting its proof authority to the child scope. -/
def StandardParserEntry.invocation {base : Val} (c : StandardParserEntry base) : Invocation base := by
  refine {
    cpu := c.cpu
    authority := c.childAuthority
    pc := c.pc
    live := c.live
    code := c.code
    multiplyImage := c.multiplyImage
    stackAlign := c.stackAlign
    radixAlign := c.radixAlign
    inputAlign := c.inputAlign
    parserAlign := c.parserAlign
    outputAlign := c.outputAlign
    constantsAlign := c.constantsAlign
    stackValid := c.stackValid
    codeValid := c.codeValid
    calleeValid := c.calleeValid
    inputValid := c.inputValid
    radixValid := c.radixValid
    outputValid := c.outputValid
    parserValid := c.parserValid
    constantsValid := c.constantsValid
    stackInput := c.stackInput
    outputInput := c.outputInput
    stackRadix := c.stackRadix
    stackOutput := c.stackOutput
    stackParser := c.stackParser
    stackConstants := c.stackConstants
    stackCode := c.stackCode
    stackCallee := c.stackCallee
    outputCode := c.outputCode
    outputCallee := c.outputCallee
    outputParser := c.outputParser
    outputConstants := c.outputConstants
    outputRadix := c.outputRadix
    returnCanonical := c.returnCanonical
    radixImage := c.radixImage
    parserImage := c.parserImage
    modulusImage := c.modulusImage
    inverseImage := c.inverseImage
    codeRights := ?_
    calleeRights := ?_
    codeReadOnly := ?_
    readInput := ?_
    readRadix := ?_
    readConstants := ?_
    readParser := ?_
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    permissions := ?_
  }
  · intro p inside
    exact ⟨(c.codeRights p inside).1, (c.codeRights p inside).2, Or.inl inside⟩
  · intro p inside
    exact ⟨(c.calleeRights p inside).1, (c.calleeRights p inside).2, Or.inr inside⟩
  · exact parser_authority_readonly _ _ _ (standard_parser_code_separate c.cpu c.stackCode c.stackCallee c.outputCode c.outputCallee)
  · intro p inside
    exact ⟨(c.readInput p inside).1, (c.readInput p inside).2, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr inside))))))⟩
  · intro p inside
    exact ⟨(c.readRadix p inside).1, (c.readRadix p inside).2, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl inside)))))⟩
  · intro p inside
    exact ⟨(c.readConstants p inside).1, (c.readConstants p inside).2, Or.inl (Or.inr (Or.inr (Or.inl inside)))⟩
  · intro p inside
    exact ⟨(c.readParser p inside).1, (c.readParser p inside).2, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl inside))))))⟩
  · intro p inside
    exact ⟨(c.readStack p inside).1, (c.readStack p inside).2, standard_parser_stack_protected base c.cpu p c.stackValid inside⟩
  · intro p inside
    exact ⟨(c.writeStack p inside).1, (c.writeStack p inside).2, Or.inl inside⟩
  · intro p inside
    exact ⟨(c.writeOutput p inside).1, (c.writeOutput p inside).2, Or.inr inside⟩
  · exact parser_authority_scoped _ _ _ (standard_parser_code_protected base c.cpu)

end Crypto.BlsG1Uncompress.X86_64
