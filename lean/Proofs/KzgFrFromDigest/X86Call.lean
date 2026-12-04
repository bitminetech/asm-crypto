import Proofs.KzgFrFromDigest.X86Memory
import Reference.KzgFrFromDigest

namespace Crypto.Kzg.FrFromDigest.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta read8_of_cell)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (byteView_read)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulus)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

abbrev MulCPU := Crypto.Kzg.FrMul.X86_64.Inputs

def radixRegion (base : Val) : Region := ⟨base + BitVec.ofNat 64 x86R2Offset, 32⟩
def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def linkageRegion (s : Cpu) : Region := ⟨stack s, 8⟩
def ownedStack (s : Cpu) : Region := ⟨(wideStack s).base, 136⟩
def codeRegion (base : Val) : Region := ⟨base, byteLength x86Instructions⟩
def multiplyCodeRegion (base : Val) := Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base)
def constantsRegion (base : Val) := Crypto.Kzg.FrMul.X86_64.poolRegion (multiplyBase base)

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (multiplyCodeRegion base).Contains p ∨
    (constantsRegion base).Contains p ∨ (linkageRegion s).Contains p ∨
      (radixRegion base).Contains p ∨ (inputRegion s).Contains p
  exclusive p := (ownedStack s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : loaded x86Instructions base cpu
  multiplyImage : Crypto.Kzg.FrMul.X86_64.loaded (multiplyBase base) cpu
  stackAlign : (stack cpu).toNat % 16 = 8
  radixAlign : (radixRegion base).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  stackValid : (wideStack cpu).Valid
  codeValid : (codeRegion base).Valid
  calleeValid : (multiplyCodeRegion base).Valid
  inputValid : (inputRegion cpu).Valid
  radixValid : (radixRegion base).Valid
  outputValid : (outputRegion cpu).Valid
  constantsValid : (constantsRegion base).Valid
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  stackRadix : (wideStack cpu).Disjoint (radixRegion base)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackConstants : (wideStack cpu).Disjoint (constantsRegion base)
  stackCode : (wideStack cpu).Disjoint (codeRegion base)
  stackCallee : (wideStack cpu).Disjoint (multiplyCodeRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputCallee : (outputRegion cpu).Disjoint (multiplyCodeRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  codeRights : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  calleeRights : ∀ p, (multiplyCodeRegion base).Contains p → canonical p = true ∧ authority.executable p
  codeReadOnly : ∀ p, authority.executable p → ¬authority.writable p
  outputRadix : (outputRegion cpu).Disjoint (radixRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readRadix : ∀ p, (radixRegion base).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  radixImage : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  modulusImage : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu (multiplyBase base)) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (multiplyBase base) 32 = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  permissions : ScopedAuthority (scope base cpu) authority

private theorem within (r : Region) (valid : r.Valid) (offset width : Nat) (nonempty : 0 < width)
    (fits : offset + width ≤ r.bytes) :
    let inner : Region := ⟨r.base + BitVec.ofNat 64 offset, width⟩
    inner.Valid ∧ (∀ p, inner.Contains p → r.Contains p) := by
  change r.base.toNat + r.bytes ≤ 2 ^ 64 at valid
  have off : offset < 2 ^ 64 := by omega
  have sum : r.base.toNat + offset < 2 ^ 64 := by omega
  simp only [Region.Valid, Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt off, Nat.mod_eq_of_lt sum]
  exact ⟨by omega, fun p h => by omega⟩

theorem Invocation.target {base : Val} (c : Invocation base) : canonical (multiplyBase base) = true := by
  have inside := caller_region_contains_offset _ c.calleeValid 0 (by change 0 < byteLength Crypto.Kzg.FrMul.x86Instructions; decide +kernel)
  have valid := (c.calleeRights _ inside).1
  simpa [multiplyCodeRegion, Crypto.Kzg.FrMul.X86_64.codeRegion] using valid

theorem Invocation.nextCanonical {base : Val} (c : Invocation base) : canonical (continueAt base) = true :=
  (c.codeRights _ (caller_region_contains_offset _ c.codeValid 76 (by change 76 < byteLength x86Instructions; decide +kernel))).1

theorem Invocation.inputFrame {base : Val} (c : Invocation base) : InputFrame (framed c.cpu) := by
  have sp : locals c.cpu = (wideStack c.cpu).base + 48#64 := by
    simp only [locals, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have window := within _ c.stackValid 48 32 (by decide) (by change 80 ≤ 144; decide)
  have input : (framed c.cpu).regs.get .rsi = (inputRegion c.cpu).base := framed_reg _ _ (by decide)
  have stackAddress : (framed c.cpu).regs.get .rsp = (wideStack c.cpu).base + 48#64 := (framed_stack _).trans sp
  refine ⟨?_, ?_, ?_⟩
  · rw [input]
    exact c.inputValid
  · rw [stackAddress]
    exact window.1
  · rw [input, stackAddress]
    exact fun p ⟨write, read⟩ => c.stackInput p ⟨window.2 p write, read⟩

theorem Invocation.ready {base : Val} (c : Invocation base) : CallReady base c.cpu :=
  call_ready c.cpu c.pc c.live c.target c.inputFrame

private theorem outer_at (s : Cpu) : nestedEntry s = (wideStack s).base + 40#64 := by
  simp only [nestedEntry, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Invocation.outer_bound {base : Val} (c : Invocation base) :
    (wrapperWrites c.cpu).Valid ∧ (∀ p, (wrapperWrites c.cpu).Contains p → (wideStack c.cpu).Contains p) := by
  have facts := within _ c.stackValid 40 96 (by decide) (by change 136 ≤ 144; decide)
  simpa only [wrapperWrites, outer_at] using facts

theorem Invocation.inner_bound {base : Val} (c : Invocation base) :
    (nestedScratch c.cpu).Valid ∧ (∀ p, (nestedScratch c.cpu).Contains p → (wideStack c.cpu).Contains p) := by
  have facts := within _ c.stackValid 0 40 (by decide) (by change 40 ≤ 144; decide)
  simpa only [BitVec.add_zero, nestedScratch] using facts

theorem Invocation.mul_return {base : Val} (c : Invocation base) :
    canonical ((called c.cpu).mem.readSize .q ((called c.cpu).regs.get .rsp)) = true := by
  rw [c.ready.return_word]
  exact c.nextCanonical

end Crypto.Kzg.FrFromDigest.X86_64
