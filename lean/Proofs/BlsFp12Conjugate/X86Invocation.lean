import Proofs.BlsFp12Conjugate.X86Prepare
import Proofs.BlsFp12Conjugate.X86Linked
import Proofs.BlsFp12Conjugate.RegionSlice
import Proofs.BlsFp6NegStandard.X86Return

namespace Crypto.BlsFp12Conjugate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def stack (s : Cpu) : Region := ⟨s.regs.get .rsp - 192#64, 192⟩
def outerLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def saved (s : Cpu) : Region := slice (stack s) 144 48
def nestedLink (s : Cpu) : Region := slice (stack s) 128 8
def nestedStack (s : Cpu) : Region := slice (stack s) 0 128
def constants (s : Cpu) : Region := Crypto.BlsFp6NegStandard.X86_64.constants (childStart s)

def codeRegion (s : Cpu) (i : Image) : Region := ⟨i.address s, byteLength i.bytes⟩

def scopeAt (s : Cpu) : BorrowScope where
  shared p := (∃ i, (codeRegion s i).Contains p) ∨ (constants s).Contains p ∨ (outerLink s).Contains p ∨
    ((whole (input s)).Contains p ∧ ¬(whole (output s)).Contains p)
  exclusive p := (whole (output s)).Contains p ∨ (stack s).Contains p

abbrev Readable (authority : Authority) (r : Region) :=
  ∀ p, r.Contains p → canonical p = true ∧ authority.readable p
abbrev Writable (authority : Authority) (r : Region) :=
  ∀ p, r.Contains p → canonical p = true ∧ authority.writable p

structure Boundary (s : Cpu) : Prop where
  live : s.ms = none
  callTarget : canonical (calleeAddr s.rip) = true
  childTargets : ∀ site : Crypto.BlsFp6NegStandard.X86_64.CallSite, canonical (site.target (childStart s)) = true
  childLinks : ∀ site : Crypto.BlsFp6NegStandard.X86_64.CallSite, canonical (site.link (childStart s)) = true
  resumeCanonical : canonical (resume s.rip) = true
  returnCanonical : canonical (s.mem.readSize .q (outerLink s).base) = true
  sourceValid : (whole (input s)).Valid
  outputValid : (whole (output s)).Valid
  stackValid : (stack s).Valid
  linkValid : (outerLink s).Valid
  constantsValid : (constants s).Valid
  separate : (whole (output s)).Disjoint (whole (input s))
  stackInput : (stack s).Disjoint (whole (input s))
  stackOutput : (stack s).Disjoint (whole (output s))
  stackLink : (stack s).Disjoint (outerLink s)
  stackConstants : (stack s).Disjoint (constants s)
  outputLink : (whole (output s)).Disjoint (outerLink s)
  outputConstants : (whole (output s)).Disjoint (constants s)
  canonicalInput : (readLimbs (byteView s.mem) (input s)).canonical
  modulus : readWords (byteView s.mem) (constants s).base = modulusWords

structure Grants (s : Cpu) (a : Authority) : Prop where
  source : Readable a (whole (input s))
  output : Writable a (whole (output s))
  stackRead : Readable a (stack s)
  stackWrite : Writable a (stack s)
  link : Readable a (outerLink s)
  constants : Readable a (constants s)

structure Invocation (base : Val) where
  cpu : Cpu
  pc : cpu.rip = base
  boundary : Boundary cpu
  authority : Authority
  images : ∀ image : Image, Crypto.X86_64.FieldReplay.loaded image.bytes (image.address cpu) cpu
  executable : ∀ image p, (codeRegion cpu image).Contains p → canonical p = true ∧ authority.executable p
  allowed : Grants cpu authority
  codeExtent : ∀ image, (codeRegion cpu image).Valid
  separateResult : ∀ image, (whole (output cpu)).Disjoint (codeRegion cpu image)
  separateStack : ∀ image, (stack cpu).Disjoint (codeRegion cpu image)
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  resultAligned : (output cpu).toNat % 8 = 0
  leftAligned : (input cpu).toNat % 8 = 0
  poolAligned : (constants cpu).base.toNat % 8 = 0

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scopeAt c.cpu)

def Invocation.borrowed {base : Val} (c : Invocation base) : Authority where
  readable p := c.authority.readable p ∧ (scopeAt c.cpu).protected p
  writable p := c.authority.writable p ∧ (scopeAt c.cpu).exclusive p
  executable p := c.authority.executable p ∧ ∃ image, (codeRegion c.cpu image).Contains p

theorem Invocation.scope {base : Val} (c : Invocation base) :
    ScopedAuthority (scopeAt c.cpu) c.borrowed :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩

theorem Invocation.mapped {base : Val} (c : Invocation base) : Placed c.cpu c.cpu c.borrowed := by
  refine ⟨c.images, fun image => ⟨?_, ?_⟩⟩
  · intro i fits
    have owned := caller_region_contains_offset _ (c.codeExtent image) i fits
    have haveExec := c.executable image _ owned
    exact ⟨haveExec.1, haveExec.2, image, owned⟩
  · intro p executable writable
    obtain ⟨other, inCode⟩ := executable.2
    rcases writable.2 with out | stack
    · exact c.separateResult other p ⟨out, inCode⟩
    · exact c.separateStack other p ⟨stack, inCode⟩

theorem Invocation.grants {base : Val} (c : Invocation base) : Grants c.cpu c.borrowed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p h
    obtain ⟨canonical, read⟩ := c.allowed.source p h
    exact ⟨canonical, read, .inl (.inr (.inr (.inr ⟨h, fun o => c.boundary.separate p ⟨o, h⟩⟩)))⟩
  · intro p h
    obtain ⟨canonical, write⟩ := c.allowed.output p h
    exact ⟨canonical, write, .inl h⟩
  · intro p h
    obtain ⟨canonical, read⟩ := c.allowed.stackRead p h
    exact ⟨canonical, read, .inr (.inr h)⟩
  · intro p h
    obtain ⟨canonical, write⟩ := c.allowed.stackWrite p h
    exact ⟨canonical, write, .inr h⟩
  · intro p h
    obtain ⟨canonical, read⟩ := c.allowed.link p h
    exact ⟨canonical, read, .inl (.inr (.inr (.inl h)))⟩
  · intro p h
    obtain ⟨canonical, read⟩ := c.allowed.constants p h
    exact ⟨canonical, read, .inl (.inr (.inl h))⟩

theorem Invocation.held {base : Val} (c : Invocation base) : ImageBorrow c.cpu (scopeAt c.cpu) := by
  constructor
  intro image i fit
  exact .inl (.inl ⟨image, caller_region_contains_offset _ (c.codeExtent image) _ fit⟩)


theorem saved_in_stack (s : Cpu) (b : Boundary s) (p : Val) (h : (saved s).Contains p) :
    (stack s).Contains p :=
  slice_inside _ 144 48 b.stackValid (by change 144 + 48 ≤ 192; decide) (by decide) p h

theorem nested_link_in_stack (s : Cpu) (b : Boundary s) (p : Val) (h : (nestedLink s).Contains p) :
    (stack s).Contains p :=
  slice_inside _ 128 8 b.stackValid (by change 128 + 8 ≤ 192; decide) (by decide) p h

theorem nested_stack_in_stack (s : Cpu) (b : Boundary s) (p : Val) (h : (nestedStack s).Contains p) :
    (stack s).Contains p :=
  slice_inside _ 0 128 b.stackValid (by change 0 + 128 ≤ 192; decide) (by decide) p h

theorem saved_addr (s : Cpu) : (saved s).base = s.regs.get .rsp - 48#64 := by
  simp [saved, slice, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem nested_link_addr (s : Cpu) : (nestedLink s).base = s.regs.get .rsp - 64#64 := by
  simp [nestedLink, slice, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Crypto.BlsFp12Conjugate.X86_64
