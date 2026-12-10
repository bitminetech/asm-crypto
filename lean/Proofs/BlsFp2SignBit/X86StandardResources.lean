import Proofs.BlsFp2SignBit.X86StandardFragments
import Proofs.BlsFpSignBit.X86StandardCall
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)

def stack (s : Cpu) : Val := s.regs.get .rsp

def wideStack (s : Cpu) : Region := ⟨stack s - 344#64, 352⟩
def ownedStack (s : Cpu) : Region := regionSlice (wideStack s) 0 344
def linkRegion (s : Cpu) : Region := regionSlice (wideStack s) 344 8
def componentWide (s : Cpu) : Region := regionSlice (wideStack s) 0 288
def componentOwned (s : Cpu) : Region := regionSlice (wideStack s) 0 280
def componentLink (s : Cpu) : Region := regionSlice (wideStack s) 280 8
def localSign (s : Cpu) : Region := regionSlice (wideStack s) 288 8

def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 96⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 8⟩
def coefficient (s : Cpu) (upper : Bool) := regionSlice (inputRegion s) (if upper then 48 else 0) 48

def imageRegion (base : Val) (r : Image) : Region := ⟨r.address base, byteLength r.bytes⟩
abbrev constantPool (base : Val) := Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (signBase base)

abbrev childPool (base : Val) := Crypto.BlsFpSignBit.X86_64.StandardCall.childConstantsRegion (signBase base)

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ r, (imageRegion base r).Contains p) ∨ (constantPool base).Contains p ∨
    (linkRegion s).Contains p ∨ (inputRegion s).Contains p ∨ (childPool base).Contains p
  exclusive p := (ownedStack s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  imageValid : ∀ r : Image, (imageRegion base r).Valid
  stackValid : (wideStack cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  childConstantsValid : (childPool base).Valid
  constantsValid : (constantPool base).Valid
  stackAlign : (stack cpu).toNat % 16 = 8
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  childConstantAlign : (childPool base).base.toNat % 8 = 0
  constantAlign : (constantPool base).base.toNat % 8 = 0
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackChildConstants : (wideStack cpu).Disjoint (childPool base)
  stackConstants : (wideStack cpu).Disjoint (constantPool base)
  stackImages : ∀ r, (wideStack cpu).Disjoint (imageRegion base r)
  outputImages : ∀ r, (outputRegion cpu).Disjoint (imageRegion base r)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  outputChildConstants : (outputRegion cpu).Disjoint (childPool base)
  outputConstants : (outputRegion cpu).Disjoint (constantPool base)
  imageRights : ∀ r p, (imageRegion base r).Contains p → canonical p = true ∧ authority.executable p
  codeReadOnly : ∀ p, authority.executable p → ¬authority.writable p
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readChildConstants : ∀ p, (childPool base).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantPool base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  lowCanonical : (readLimbs cpu.mem (coefficient cpu false).base).value < modulus
  highCanonical : (readLimbs cpu.mem (coefficient cpu true).base).value < modulus
  parentModulus : readLimbs cpu.mem (constantPool base).base = modulusWords
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (Crypto.BlsFpSignBit.X86_64.StandardCall.canonicalBase (signBase base))) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (Crypto.BlsFpSignBit.X86_64.StandardCall.canonicalBase (signBase base))) 48 =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  permissions : ScopedAuthority (scope base cpu) authority

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)

theorem Invocation.code_authority {base : Val} (c : Invocation base) (r : Image) :
    CodeAuthority r.bytes (r.address base) c.authority :=
  ⟨fun n fits => c.imageRights r _ (caller_region_contains_offset _ (c.imageValid r) n fits), c.codeReadOnly⟩

theorem Invocation.component_valid {base : Val} (c : Invocation base) : (componentWide c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by change 0 + 288 ≤ 352; decide)

theorem Invocation.component_frame_inside {base : Val} (c : Invocation base) (p : Val)
    (held : (componentWide c.cpu).Contains p) : (wideStack c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stackValid (by change 0 + 288 ≤ 352; decide) p held

theorem Invocation.component_separate {base : Val} (c : Invocation base) :
    (componentWide c.cpu).Disjoint (localSign c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 288 + 8 ≤ 352; decide)

theorem component_stack (start child : Cpu) (sp : stack child = stack start - 64#64) :
    Crypto.BlsFpSignBit.X86_64.StandardCall.wideStack child = componentWide start := by
  unfold Crypto.BlsFpSignBit.X86_64.StandardCall.wideStack Crypto.BlsFpCanonical.X86_64.StandardCall.stack componentWide regionSlice wideStack
  change (⟨stack child - 280#64, 288⟩ : Region) = _
  rw [sp, BitVec.sub_sub]
  simp

theorem local_sign_address (s : Cpu) : (localSign s).base = stack s - 56#64 := by
  simp [localSign, regionSlice, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Crypto.BlsFp2SignBit.X86_64.StandardCall
