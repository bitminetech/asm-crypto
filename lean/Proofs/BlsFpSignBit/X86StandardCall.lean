import Proofs.BlsFpSignBit.X86StandardLinked
import Proofs.BlsFpCanonical.X86StandardCall

namespace Crypto.BlsFpSignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.BlsFpSignBit.Standard
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFpCanonical.X86_64.StandardCall (stack locals nestedEntry)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)

def wideStack (s : Cpu) : Region := ⟨stack s - 280#64, 288⟩
def ownedStack (s : Cpu) : Region := ⟨(wideStack s).base, 280⟩
def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 48⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 8⟩
def linkageRegion (s : Cpu) : Region := ⟨stack s, 8⟩
def imageRegion (base : Val) (r : Image) : Region := ⟨r.address base, byteLength r.bytes⟩
def constantsRegion (base : Val) : Region := ⟨base + BitVec.ofInt 64 x86ModulusDelta, 56⟩
def childConstantsRegion (base : Val) := Crypto.BlsFpCanonical.X86_64.StandardCall.constantsRegion (canonicalBase base)

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ r, (imageRegion base r).Contains p) ∨ (constantsRegion base).Contains p ∨ (childConstantsRegion base).Contains p ∨
    (linkageRegion s).Contains p ∨ ((inputRegion s).Contains p ∧ ¬(outputRegion s).Contains p)
  exclusive p := (ownedStack s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  stackAlign : (stack cpu).toNat % 16 = 8
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  childConstantAlign : (childConstantsRegion base).base.toNat % 8 = 0
  constantAlign : (constantsRegion base).base.toNat % 8 = 0
  stackValid : (wideStack cpu).Valid
  imageValid : ∀ r, (imageRegion base r).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  childConstantsValid : (childConstantsRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackChildConstants : (wideStack cpu).Disjoint (childConstantsRegion base)
  stackConstants : (wideStack cpu).Disjoint (constantsRegion base)
  stackImages : ∀ r, (wideStack cpu).Disjoint (imageRegion base r)
  outputImages : ∀ r, (outputRegion cpu).Disjoint (imageRegion base r)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  outputChildConstants : (outputRegion cpu).Disjoint (childConstantsRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  imageRights : ∀ r p, (imageRegion base r).Contains p → canonical p = true ∧ authority.executable p
  codeReadOnly : ∀ p, authority.executable p → ¬authority.writable p
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readChildConstants : ∀ p, (childConstantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  inputCanonical : (readLimbs cpu.mem (inputRegion cpu).base).value < modulus
  parentModulus : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (canonicalBase base)) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (canonicalBase base)) 48 =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  permissions : ScopedAuthority (scope base cpu) authority

theorem Invocation.target {base : Val} (c : Invocation base) : canonical (canonicalBase base) = true := by
  let child := Image.child .wrapper
  have inCode := caller_region_contains_offset _ (c.imageValid child) 0 (by change 0 < 93; decide)
  have code := (c.imageRights child _ inCode).1
  simpa only [imageRegion, child, Image.address, Crypto.BlsFpCanonical.X86_64.StandardCall.Image.address, BitVec.add_zero] using code

set_option maxRecDepth 6000 in
theorem Invocation.nextCanonical {base : Val} (c : Invocation base) : canonical (continueAt base) = true :=
  (c.imageRights .wrapper _ (caller_region_contains_offset _ (c.imageValid .wrapper) 26 (by change 26 < 153; decide))).1

theorem Invocation.ready {base : Val} (c : Invocation base) : CallFacts base c.cpu := call_facts c.cpu c.pc c.live c.target

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)

end Crypto.BlsFpSignBit.X86_64.StandardCall
