import Proofs.KzgFrFromU64.X86Memory
import Reference.KzgFrFromU64

namespace Crypto.Kzg.FrFromU64.X86_64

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
def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 8⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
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
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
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

def Invocation.serialAuthority {base : Val} (c : Invocation base) : Authority where
  readable p := c.authority.readable p ∧ (scope base c.cpu).protected p
  writable p := c.authority.writable p ∧ (scope base c.cpu).exclusive p
  executable p := c.authority.executable p ∧ ((codeRegion base).Contains p ∨ (multiplyCodeRegion base).Contains p)

theorem Invocation.permissions {base : Val} (c : Invocation base) :
    ScopedAuthority (scope base c.cpu) c.serialAuthority :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (h.2.imp id Or.inl)⟩

theorem Invocation.codeReadOnly {base : Val} (c : Invocation base)
    (p : Val) (exec : c.serialAuthority.executable p) (write : c.serialAuthority.writable p) : False := by
  have subset (h : (ownedStack c.cpu).Contains p) : (wideStack c.cpu).Contains p := by
    change (wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 144
    exact ⟨h.1, by have upper : p.toNat < (wideStack c.cpu).base.toNat + 136 := h.2; omega⟩
  rcases exec.2 with wrapper | child <;> rcases write.2 with stack | output
  · exact c.stackCode _ ⟨subset stack, wrapper⟩
  · exact c.outputCode _ ⟨output, wrapper⟩
  · exact c.stackCallee _ ⟨subset stack, child⟩
  · exact c.outputCallee _ ⟨output, child⟩

theorem Invocation.serialCode {base : Val} (c : Invocation base) (p : Val)
    (h : (codeRegion base).Contains p) : canonical p = true ∧ c.serialAuthority.executable p :=
  let g := c.codeRights p h
  ⟨g.1, g.2, .inl h⟩

theorem Invocation.serialCallee {base : Val} (c : Invocation base) (p : Val)
    (h : (multiplyCodeRegion base).Contains p) : canonical p = true ∧ c.serialAuthority.executable p :=
  let g := c.calleeRights p h
  ⟨g.1, g.2, .inr h⟩

theorem Invocation.serialInput {base : Val} (c : Invocation base) (p : Val)
    (h : (inputRegion c.cpu).Contains p) : canonical p = true ∧ c.serialAuthority.readable p :=
  let g := c.readInput p h
  ⟨g.1, g.2, .inl (.inr (.inr (.inr (.inr (.inr h)))))⟩

theorem Invocation.serialRadix {base : Val} (c : Invocation base) (p : Val)
    (h : (radixRegion base).Contains p) : canonical p = true ∧ c.serialAuthority.readable p :=
  let g := c.readRadix p h
  ⟨g.1, g.2, .inl (.inr (.inr (.inr (.inr (.inl h)))))⟩

theorem Invocation.serialConstants {base : Val} (c : Invocation base) (p : Val)
    (h : (constantsRegion base).Contains p) : canonical p = true ∧ c.serialAuthority.readable p :=
  let g := c.readConstants p h
  ⟨g.1, g.2, .inl (.inr (.inr (.inl h)))⟩

theorem Invocation.serialStackRead {base : Val} (c : Invocation base) (p : Val)
    (h : (wideStack c.cpu).Contains p) : canonical p = true ∧ c.serialAuthority.readable p := by
  have g := c.readStack p h
  refine ⟨g.1, g.2, ?_⟩
  have limit : (wideStack c.cpu).base.toNat + 144 ≤ 2^64 := c.stackValid
  have low : (wideStack c.cpu).base.toNat ≤ p.toNat := h.1
  have high : p.toNat < (wideStack c.cpu).base.toNat + 144 := h.2
  by_cases bytes : p.toNat < (wideStack c.cpu).base.toNat + 136
  · exact .inr (.inl ⟨low, bytes⟩)
  · refine .inl (.inr (.inr (.inr (.inl ?_))))
    have sp : stack c.cpu = (wideStack c.cpu).base + 136#64 := (BitVec.sub_add_cancel _ _).symm
    change (stack c.cpu).toNat ≤ p.toNat ∧ p.toNat < (stack c.cpu).toNat + 8
    rw [sp, BitVec.toNat_add, Nat.mod_eq_of_lt (by change _ + 136 < 2^64; omega)]
    change (wideStack c.cpu).base.toNat + 136 ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 136 + 8
    omega

theorem Invocation.serialStackWrite {base : Val} (c : Invocation base) (p : Val)
    (h : (ownedStack c.cpu).Contains p) : canonical p = true ∧ c.serialAuthority.writable p :=
  let g := c.writeStack p h
  ⟨g.1, g.2, .inl h⟩

theorem Invocation.serialOutput {base : Val} (c : Invocation base) (p : Val)
    (h : (outputRegion c.cpu).Contains p) : canonical p = true ∧ c.serialAuthority.writable p :=
  let g := c.writeOutput p h
  ⟨g.1, g.2, .inr h⟩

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
  (c.codeRights _ (caller_region_contains_offset _ c.codeValid 57 (by change 57 < byteLength x86Instructions; decide +kernel))).1

theorem Invocation.input_preserved {base : Val} (c : Invocation base) :
    (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).readSize .q (c.cpu.regs.get .rdi) = inputValue c.cpu := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  have inside := caller_region_contains_offset (inputRegion c.cpu) c.inputValid j hj
  have apart : ¬ (wideStack c.cpu).Contains ((inputRegion c.cpu).base + BitVec.ofNat 64 j) :=
    fun h => c.stackInput _ ⟨h, inside⟩
  have past := Crypto.ARM64.Imported.caller_outside_delta _ c.stackValid _ apart
  have loc : Crypto.HMACSHA256.X86_64.savedBase c.cpu = (wideStack c.cpu).base + 88#64 := by
    simp only [Crypto.HMACSHA256.X86_64.savedBase, wideStack, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have away : 48 ≤ (((inputRegion c.cpu).base + BitVec.ofNat 64 j) -
      Crypto.HMACSHA256.X86_64.savedBase c.cpu).toNat := by
    rw [loc]
    exact outside_offset _ _ 144 88 48 (by decide) past
  rw [← Crypto.HMACSHA256.X86_64.frame_saved_memory .key c.cpu]
  exact Crypto.HMACSHA256.X86_64.frame_saved_outside .key c.cpu _ away

theorem Invocation.ready {base : Val} (c : Invocation base) : CallReady base c.cpu :=
  call_ready c.cpu c.pc c.live c.target c.input_preserved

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

end Crypto.Kzg.FrFromU64.X86_64
