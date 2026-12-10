import Proofs.BlsFpCanonical.X86Call
import Proofs.BlsFpFromBytes.X86StandardStart
import Proofs.BlsFpMul.X86StandardCall
import Proofs.BlsFpFromBytes.Arithmetic

namespace Crypto.BlsFpFromBytes.StandardX86_64

open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.Standard
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFpCanonical.X86_64 (stack wideStack nestedEntry locals wrapperWrites nestedScratch framed framed_reg framed_stack within)

def multiplyBase (base : Val) : Val := base + BitVec.ofInt 64 x86MulDelta
def continueAt (base : Val) : Val := base + 179#64

def radixRegion (base : Val) : Region := ⟨base + BitVec.ofNat 64 (x86PoolDelta + 104), 48⟩
def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 48⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 48⟩
def linkageRegion (s : Cpu) : Region := ⟨stack s, 8⟩
def ownedStack (s : Cpu) : Region := ⟨(wideStack s).base, 168⟩
def codeRegion (base : Val) : Region := ⟨base, byteLength x86Instructions⟩
def multiplyCodeRegion (base : Val) := Crypto.BlsFpMul.X86_64.StandardCall.codeRegion (multiplyBase base)
def constantsRegion (base : Val) := Crypto.BlsFpMul.X86_64.StandardCall.poolRegion (multiplyBase base)

def parserRegion (base : Val) : Region := ⟨base + BitVec.ofNat 64 x86PoolDelta, 48⟩

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (multiplyCodeRegion base).Contains p ∨
    (constantsRegion base).Contains p ∨ (linkageRegion s).Contains p ∨
      (radixRegion base).Contains p ∨ (parserRegion base).Contains p ∨ (inputRegion s).Contains p
  exclusive p := (ownedStack s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : Crypto.X86_64.FieldReplay.loaded x86Instructions base cpu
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
  codeReadOnly : ∀ p, authority.executable p → ¬authority.writable p
  outputRadix : (outputRegion cpu).Disjoint (radixRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readRadix : ∀ p, (radixRegion base).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readParser : ∀ p, (parserRegion base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  radixImage : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  parserImage : readLimbs cpu.mem (parserRegion base).base = modulusWords
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu (multiplyBase base) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu (multiplyBase base) 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  permissions : ScopedAuthority (scope base cpu) authority

theorem Invocation.target {base : Val} (c : Invocation base) : canonical (multiplyBase base) = true := by
  have inside := caller_region_contains_offset _ c.calleeValid 0 (by change 0 < byteLength Crypto.BlsFpMul.Standard.x86Instructions; decide +kernel)
  have valid := (c.calleeRights _ inside).1
  simpa [multiplyCodeRegion, Crypto.BlsFpMul.X86_64.StandardCall.codeRegion] using valid

theorem Invocation.nextCanonical {base : Val} (c : Invocation base) : canonical (continueAt base) = true :=
  (c.codeRights _ (caller_region_contains_offset _ c.codeValid 179 (by change 179 < byteLength x86Instructions; decide +kernel))).1

theorem Invocation.inputFrame {base : Val} (c : Invocation base) : InputFrame (framed c.cpu) := by
  have sp : locals c.cpu = (wideStack c.cpu).base + 64#64 := by
    simp only [locals, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have window := within _ c.stackValid 64 48 (by decide) (by change 112 ≤ 176; decide)
  have input : (framed c.cpu).regs.get .rdi = (inputRegion c.cpu).base := framed_reg _ _ (by decide)
  have stackAddress : (framed c.cpu).regs.get .rsp = (wideStack c.cpu).base + 64#64 := (framed_stack _).trans sp
  refine ⟨?_, ?_, ?_⟩
  · rw [input]
    exact c.inputValid
  · rw [stackAddress]
    exact window.1
  · rw [input, stackAddress]
    exact fun p ⟨write, read⟩ => c.stackInput p ⟨window.2 p write, read⟩

private theorem outer_at (s : Cpu) : nestedEntry s = (wideStack s).base + 56#64 := by
  simp only [nestedEntry, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Invocation.outer_bound {base : Val} (c : Invocation base) :
    (wrapperWrites c.cpu).Valid ∧ (∀ p, (wrapperWrites c.cpu).Contains p → (wideStack c.cpu).Contains p) := by
  have facts := within _ c.stackValid 56 112 (by decide) (by change 168 ≤ 176; decide)
  simpa only [wrapperWrites, outer_at] using facts

theorem Invocation.inner_bound {base : Val} (c : Invocation base) :
    (nestedScratch c.cpu).Valid ∧ (∀ p, (nestedScratch c.cpu).Contains p → (wideStack c.cpu).Contains p) := by
  have facts := within _ c.stackValid 0 56 (by decide) (by change 56 ≤ 176; decide)
  simpa only [BitVec.add_zero, nestedScratch] using facts


theorem Invocation.rejectCanonical {base : Val} (c : Invocation base) : canonical (base + 199#64) = true :=
  (c.codeRights _ (caller_region_contains_offset _ c.codeValid 199 (by change 199 < byteLength x86Instructions; decide +kernel))).1

def Invocation.bytes {base : Val} (c : Invocation base) :=
  (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes

def Invocation.valid {base : Val} (c : Invocation base) : Prop := inputValue c.bytes < modulus

theorem constants_address (base : Val) : (parserRegion base).base = modulusAddress base := by rfl

theorem Invocation.savedInputFrame {base : Val} (c : Invocation base) : InputFrame (savedDestination c.cpu) := by
  have source : (savedDestination c.cpu).regs.get .rdi = (framed c.cpu).regs.get .rdi := by
    simp only [savedDestination, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rdi)]
  have stack : (savedDestination c.cpu).regs.get .rsp = (framed c.cpu).regs.get .rsp := by
    simp only [savedDestination, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsp)]
  refine ⟨?_, ?_, ?_⟩
  · rw [source]; exact c.inputFrame.input
  · rw [stack]; exact c.inputFrame.stack
  · rw [stack, source]; exact c.inputFrame.apart

end Crypto.BlsFpFromBytes.StandardX86_64
