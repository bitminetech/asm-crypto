import Proofs.BlsFpCanonical.X86StandardMemory

namespace Crypto.BlsFpCanonical.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.BlsFpCanonical.Standard
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta read8_of_cell)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpMul.X86_64.StandardCall (readLimbs)
open Crypto.X86_64 (byteView_read)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 48⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 48⟩
def linkageRegion (s : Cpu) : Region := ⟨stack s, 8⟩
def ownedStack (s : Cpu) : Region := ⟨(wideStack s).base, 168⟩
def codeRegion (base : Val) : Region := ⟨base, byteLength x86Instructions⟩
def multiplyCodeRegion (base : Val) := Crypto.BlsFpMul.X86_64.StandardCall.codeRegion (multiplyBase base)
def constantsRegion (base : Val) := Crypto.BlsFpMul.X86_64.StandardCall.poolRegion (multiplyBase base)

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (multiplyCodeRegion base).Contains p ∨
    (constantsRegion base).Contains p ∨ (linkageRegion s).Contains p ∨
      ((inputRegion s).Contains p ∧ ¬(outputRegion s).Contains p)
  exclusive p := (ownedStack s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : loaded x86Instructions base cpu
  multiplyImage : Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyBase base) cpu
  stackAlign : (stack cpu).toNat % 16 = 8
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  stackValid : (wideStack cpu).Valid
  codeValid : (codeRegion base).Valid
  calleeValid : (multiplyCodeRegion base).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  constantsValid : (constantsRegion base).Valid
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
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
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  shares : (outputRegion cpu).Disjoint (inputRegion cpu)
  inputCanonical : (readLimbs cpu.mem (inputRegion cpu).base).value < modulus
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu (multiplyBase base) = Crypto.BlsFpNeg.modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu (multiplyBase base) 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure BorrowedInvocation (base : Val) where
  serial : Invocation base
  permissions : ScopedAuthority (scope base serial.cpu) serial.authority

theorem within (r : Region) (valid : r.Valid) (offset width : Nat) (nonempty : 0 < width)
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
  have inside := caller_region_contains_offset _ c.calleeValid 0 (by change 0 < byteLength Crypto.BlsFpMul.Standard.x86Instructions; decide +kernel)
  have valid := (c.calleeRights _ inside).1
  simpa [multiplyCodeRegion, Crypto.BlsFpMul.X86_64.StandardCall.codeRegion] using valid

theorem Invocation.nextCanonical {base : Val} (c : Invocation base) : canonical (continueAt base) = true :=
  (c.codeRights _ (caller_region_contains_offset _ c.codeValid 78 (by change 78 < byteLength x86Instructions; decide +kernel))).1

theorem Invocation.ready {base : Val} (c : Invocation base) : CallReady base c.cpu :=
  call_ready c.cpu c.pc c.live c.target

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

theorem Invocation.mul_return {base : Val} (c : Invocation base) :
    canonical ((called c.cpu).mem.readSize .q ((called c.cpu).regs.get .rsp)) = true := by
  rw [c.ready.return_word]
  exact c.nextCanonical

end Crypto.BlsFpCanonical.X86_64.StandardCall
