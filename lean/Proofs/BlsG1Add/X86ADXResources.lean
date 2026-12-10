import Proofs.BlsG1Add.X86ADXLinked
import Proofs.BlsG1Add.X86ADXEntry
import Proofs.BlsG1Double.Representation

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64 (layout)
open Crypto.BlsG1Double (Operation)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg (Words modulusWords modulus)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)

def stackRegion (s : Cpu) : Region := ⟨s.regs.get .rsp-1384#64,1384⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩
def poolRegion (base : Val) : Operation → Region
  | .add => ⟨base+71920#64,48⟩
  | .sub => ⟨base+72168#64,48⟩
  | .mul => ⟨base+74328#64,56⟩
def oneRegion (base : Val) : Region := ⟨base+67528#64,48⟩
def imageRegion (base : Val) (r : Image) : Region := ⟨r.address base,byteLength r.bytes⟩

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ image, (imageRegion base image).Contains p) ∨ (∃ op, (poolRegion base op).Contains p) ∨ (oneRegion base).Contains p ∨
    (linkRegion s).Contains p ∨ ((∃ second, (pointRegion (source (layout s) second)).Contains p) ∧
      ¬(pointRegion (layout s).destination).Contains p)
  exclusive p := (pointRegion (layout s).destination).Contains p ∨ (stackRegion s).Contains p

abbrev CanRead (r : Region) (a : Authority) := ∀ p, r.Contains p → canonical p = true ∧ a.readable p
abbrev CanWrite (r : Region) (a : Authority) := ∀ p, r.Contains p → canonical p = true ∧ a.writable p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : ∀ r : Image, loaded r.bytes (r.address base) cpu
  codeExtent : ∀ r, (imageRegion base r).Valid
  codeRights : ∀ r : Image, CodeAuthority r.bytes (r.address base) authority
  sourceValid : ∀ second, (pointRegion (source (layout cpu) second)).Valid
  outputValid : (pointRegion (layout cpu).destination).Valid
  stackValid : (stackRegion cpu).Valid
  poolValid : ∀ op, (poolRegion base op).Valid
  oneValid : (oneRegion base).Valid
  linkValid : (linkRegion cpu).Valid
  stackSource : ∀ second, (stackRegion cpu).Disjoint (pointRegion (source (layout cpu) second))
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination)
  stackLink : (stackRegion cpu).Disjoint (linkRegion cpu)
  stackPool : ∀ op, (stackRegion cpu).Disjoint (poolRegion base op)
  stackOne : (stackRegion cpu).Disjoint (oneRegion base)
  stackCode : ∀ r, (stackRegion cpu).Disjoint (imageRegion base r)
  outLink : (pointRegion (layout cpu).destination).Disjoint (linkRegion cpu)
  outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (poolRegion base op)
  outOne : (pointRegion (layout cpu).destination).Disjoint (oneRegion base)
  outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (imageRegion base r)
  aliases : ∀ second, (layout cpu).destination = source (layout cpu) second ∨
    (pointRegion (layout cpu).destination).Disjoint (pointRegion (source (layout cpu) second))
  readSource : ∀ second, CanRead (pointRegion (source (layout cpu) second)) authority
  readStack : CanRead (stackRegion cpu) authority
  readPool : ∀ op, CanRead (poolRegion base op) authority
  readOne : CanRead (oneRegion base) authority
  readLink : CanRead (linkRegion cpu) authority
  writeStack : CanWrite (stackRegion cpu) authority
  writeOutput : CanWrite (pointRegion (layout cpu).destination) authority
  alignedSource : ∀ second, (source (layout cpu) second).toNat % 8 = 0
  alignedOutput : (layout cpu).destination.toNat % 8 = 0
  alignedStack : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (linkRegion cpu).base) = true
  calleeCanonical : ∀ stage ∈ stages, canonical (callee base stage) = true
  resumeCanonical : ∀ offset ∈ StandardImage.x86ADXCalls, canonical (resume base offset) = true
  canonicalInput : ∀ second i, inputValue (layout cpu) (byteView cpu.mem) second i < modulus
  oneMatches : (readWords (byteView cpu.mem) (oneRegion base).base).value = 2^384 % modulus
  doubleCanonical : canonical (Image.double.address base) = true
  selectorCanonical : canonical (Image.selector.address base) = true
  doubleResume : canonical (resume base 792) = true
  selectorResume : canonical (resume base 806) = true
  modulusMatches : ∀ op, readWords (byteView cpu.mem) (poolRegion base op).base = modulusWords
  inverseMatches : cpu.mem.readSize .q ((poolRegion base .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  scopeAuthority : ScopedAuthority (scopeAt base cpu) authority

theorem work_slice (s : Cpu) : workRegion (layout s) = slice (stackRegion s) 608 720 := by
  unfold layout workRegion slice stackRegion
  have fixed (x : Val) : x-776#64 = x-1384#64+608#64 := by bv_omega
  rw [fixed]

theorem spill_slice (s : Cpu) : (layout s).spill = slice (stackRegion s) 544 64 := by
  unfold layout slice stackRegion
  have fixed (x : Val) : x-840#64 = x-1384#64+544#64 := by bv_omega
  rw [fixed]

theorem work_inside {base : Val} (c : Invocation base) (p : Val) :
    (workRegion (layout c.cpu)).Contains p → (stackRegion c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change 1328 ≤ 1384; decide) (by decide) p

theorem spill_inside {base : Val} (c : Invocation base) (p : Val) :
    (layout c.cpu).spill.Contains p → (stackRegion c.cpu).Contains p := by
  rw [spill_slice]
  exact slice_inside _ _ _ c.stackValid (by change 608 ≤ 1384; decide) (by decide) p

theorem layout_valid {base : Val} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.sourceValid, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change 1328 ≤ 1384; decide) (by decide)
  · exact fun second p h => c.stackSource second p ⟨work_inside c p h.2,h.1⟩
  · exact fun second p h => c.stackSource second p ⟨spill_inside c p h.1,h.2⟩
  · rw [spill_slice, work_slice]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by change 608 ≤ 608; decide) (by change 1328 ≤ 1384; decide) (by decide) (by decide)

theorem code_held {base : Val} (c : Invocation base) (r : Image) (i : Nat) (fit : i < byteLength r.bytes) :
    (scopeAt base c.cpu).protected (r.address base + BitVec.ofNat 64 i) :=
  .inl (.inl ⟨r, caller_region_contains_offset _ (c.codeExtent r) i fit⟩)

theorem region_operand {base : Val} (c : Invocation base) (op : Operand) :
    (op.region (layout c.cpu)).Valid ∧ CanRead (op.region (layout c.cpu)) c.authority := by
  cases op with
  | first i =>
    exact ⟨inputSlot_valid (layout_valid c) false i,
      fun p h => c.readSource false p (inputSlot_inside (layout_valid c) false i p h)⟩
  | second i =>
    exact ⟨inputSlot_valid (layout_valid c) true i,
      fun p h => c.readSource true p (inputSlot_inside (layout_valid c) true i p h)⟩
  | temporary i =>
    exact ⟨workSlot_valid (layout_valid c) i, fun p h =>
      c.readStack p (work_inside c p (workSlot_inside (layout_valid c) i p h))⟩

end Crypto.BlsG1Add.Standard.X86_64.ADX
