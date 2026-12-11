import Proofs.KzgFrToBytes.X86Linked
import Proofs.KzgFrCanonical.X86Call

namespace Crypto.Kzg.FrToBytes.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.FrCanonical.X86_64 (stack locals nestedEntry)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulus)

def wideStack (s : Cpu) : Region := ⟨stack s - 232#64, 240⟩
def ownedStack (s : Cpu) : Region := ⟨(wideStack s).base, 232⟩
def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def linkageRegion (s : Cpu) : Region := ⟨stack s, 8⟩
def imageRegion (base : Val) (r : Image) : Region := ⟨r.address base, byteLength r.bytes⟩
def constantsRegion (base : Val) := Crypto.Kzg.FrCanonical.X86_64.constantsRegion (canonicalBase base)

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ r, (imageRegion base r).Contains p) ∨ (constantsRegion base).Contains p ∨
    (linkageRegion s).Contains p ∨ (inputRegion s).Contains p
  exclusive p := (ownedStack s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  stackAlign : (stack cpu).toNat % 16 = 8
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  constantAlign : (constantsRegion base).base.toNat % 8 = 0
  stackValid : (wideStack cpu).Valid
  imageValid : ∀ r, (imageRegion base r).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  constantsValid : (constantsRegion base).Valid
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackConstants : (wideStack cpu).Disjoint (constantsRegion base)
  stackImages : ∀ r, (wideStack cpu).Disjoint (imageRegion base r)
  outputImages : ∀ r, (outputRegion cpu).Disjoint (imageRegion base r)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  imageRights : ∀ r p, (imageRegion base r).Contains p → canonical p = true ∧ authority.executable p
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  modulusImage : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu
    (Crypto.Kzg.FrCanonical.X86_64.multiplyBase (canonicalBase base))) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (Crypto.Kzg.FrCanonical.X86_64.multiplyBase (canonicalBase base)) 32 =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

def Invocation.serialAuthority {base : Val} (c : Invocation base) : Authority where
  readable p := c.authority.readable p ∧ (scope base c.cpu).protected p
  writable p := c.authority.writable p ∧ (scope base c.cpu).exclusive p
  executable p := c.authority.executable p ∧ ∃ r, (imageRegion base r).Contains p

theorem Invocation.serialScope {base : Val} (c : Invocation base) :
    ScopedAuthority (scope base c.cpu) c.serialAuthority :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩

theorem Invocation.serialReadOnly {base : Val} (c : Invocation base) (p : Val)
    (exec : c.serialAuthority.executable p) (write : c.serialAuthority.writable p) : False := by
  obtain ⟨r, code⟩ := exec.2
  rcases write.2 with stack | output
  · apply c.stackImages r p ⟨⟨stack.1, ?_⟩, code⟩
    change p.toNat < (wideStack c.cpu).base.toNat + 240
    have limit : p.toNat < (wideStack c.cpu).base.toNat + 232 := stack.2
    omega
  · exact c.outputImages r p ⟨output, code⟩

theorem Invocation.serialCode {base : Val} (c : Invocation base) (r : Image) (p : Val)
    (h : (imageRegion base r).Contains p) : canonical p = true ∧ c.serialAuthority.executable p :=
  let g := c.imageRights r p h
  ⟨g.1, g.2, r, h⟩

theorem Invocation.serialStackWrite {base : Val} (c : Invocation base) (p : Val)
    (h : (ownedStack c.cpu).Contains p) : canonical p = true ∧ c.serialAuthority.writable p :=
  let g := c.writeStack p h
  ⟨g.1, g.2, .inl h⟩

theorem Invocation.serialStackRead {base : Val} (c : Invocation base) (p : Val)
    (h : (wideStack c.cpu).Contains p) : canonical p = true ∧ c.serialAuthority.readable p := by
  have g := c.readStack p h
  refine ⟨g.1, g.2, ?_⟩
  have limit : (wideStack c.cpu).base.toNat + 240 ≤ 2^64 := c.stackValid
  have low : (wideStack c.cpu).base.toNat ≤ p.toNat := h.1
  have high : p.toNat < (wideStack c.cpu).base.toNat + 240 := h.2
  by_cases bytes : p.toNat < (wideStack c.cpu).base.toNat + 232
  · exact .inr (.inl ⟨low, bytes⟩)
  · refine .inl (.inr (.inr (.inl ?_)))
    have sp : stack c.cpu = (wideStack c.cpu).base + 232#64 := (BitVec.sub_add_cancel _ _).symm
    change (stack c.cpu).toNat ≤ p.toNat ∧ p.toNat < (stack c.cpu).toNat + 8
    rw [sp, BitVec.toNat_add, Nat.mod_eq_of_lt (by change _ + 232 < 2^64; omega)]
    change (wideStack c.cpu).base.toNat + 232 ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 232 + 8
    omega

theorem Invocation.serialOutput {base : Val} (c : Invocation base) (p : Val)
    (h : (outputRegion c.cpu).Contains p) : canonical p = true ∧ c.serialAuthority.writable p :=
  let g := c.writeOutput p h
  ⟨g.1, g.2, .inr h⟩

theorem Invocation.target {base : Val} (c : Invocation base) : canonical (canonicalBase base) = true := by
  let child := Image.child .wrapper
  have inCode := caller_region_contains_offset _ (c.imageValid child) 0 (by change 0 < 65; decide)
  have code := (c.imageRights child _ inCode).1
  simpa only [imageRegion, child, Image.address, Crypto.Kzg.FrCanonical.X86_64.Image.address, BitVec.add_zero] using code

theorem Invocation.nextCanonical {base : Val} (c : Invocation base) : canonical (continueAt base) = true :=
  (c.imageRights .wrapper _ (caller_region_contains_offset _ (c.imageValid .wrapper) 26 (by change 26 < 87; decide))).1

theorem Invocation.ready {base : Val} (c : Invocation base) : CallFacts base c.cpu := call_facts c.cpu c.pc c.live c.target

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)

end Crypto.Kzg.FrToBytes.X86_64
