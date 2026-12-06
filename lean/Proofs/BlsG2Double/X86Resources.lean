import Proofs.BlsG2Double.X86Linked
import Proofs.BlsG2Double.Representation

set_option autoImplicit false

namespace Crypto.BlsG2Double.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Double (stages)
open Crypto.BlsFp6Mul (reduced)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)

def stackRegion (s : Cpu) : Region := ⟨s.regs.get .rsp-1336#64,1336⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩
def poolRegion (base : Val) : Region := ⟨base+57136#64,56⟩
def imageRegion (s : Cpu) (r : Image) : Region := ⟨r.addr s, byteLength r.bytes⟩

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ image, (imageRegion s image).Contains p) ∨ (poolRegion base).Contains p ∨
    (linkRegion s).Contains p ∨ ((pointRegion (layout s).source).Contains p ∧
      ¬(pointRegion (layout s).destination).Contains p)
  exclusive p := (pointRegion (layout s).destination).Contains p ∨ (stackRegion s).Contains p

abbrev CanRead (r : Region) (a : Authority) := ∀ p, r.Contains p → canonical p = true ∧ a.readable p
abbrev CanWrite (r : Region) (a : Authority) := ∀ p, r.Contains p → canonical p = true ∧ a.writable p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : ∀ r : Image, loaded r.bytes (r.addr cpu) cpu
  codeExtent : ∀ r, (imageRegion cpu r).Valid
  codeRights : ∀ r : Image, CodeAuthority r.bytes (r.addr cpu) authority
  wx : ∀ p, authority.executable p → ¬authority.writable p
  sourceValid : (pointRegion (layout cpu).source).Valid
  outputValid : (pointRegion (layout cpu).destination).Valid
  stackValid : (stackRegion cpu).Valid
  poolValid : (poolRegion base).Valid
  linkValid : (linkRegion cpu).Valid
  stackSource : (stackRegion cpu).Disjoint (pointRegion (layout cpu).source)
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination)
  stackLink : (stackRegion cpu).Disjoint (linkRegion cpu)
  stackPool : (stackRegion cpu).Disjoint (poolRegion base)
  stackCode : ∀ r, (stackRegion cpu).Disjoint (imageRegion cpu r)
  outLink : (pointRegion (layout cpu).destination).Disjoint (linkRegion cpu)
  outPool : (pointRegion (layout cpu).destination).Disjoint (poolRegion base)
  outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (imageRegion cpu r)
  aliases : (layout cpu).destination = (layout cpu).source ∨
    (pointRegion (layout cpu).destination).Disjoint (pointRegion (layout cpu).source)
  readSource : CanRead (pointRegion (layout cpu).source) authority
  readStack : CanRead (stackRegion cpu) authority
  readPool : CanRead (poolRegion base) authority
  readLink : CanRead (linkRegion cpu) authority
  writeStack : CanWrite (stackRegion cpu) authority
  writeOutput : CanWrite (pointRegion (layout cpu).destination) authority
  alignedSource : (layout cpu).source.toNat % 8 = 0
  alignedOutput : (layout cpu).destination.toNat % 8 = 0
  alignedStack : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (linkRegion cpu).base) = true
  calleeCanonical : ∀ stage ∈ stages, canonical (calleeAddress base stage) = true
  resumeCanonical : ∀ offset ∈ x86Calls, canonical (resume base offset) = true
  canonicalInput : ∀ i, reduced (inputValue (layout cpu) (byteView cpu.mem) i)
  modulusMatches : readWords (byteView cpu.mem) (poolRegion base).base = modulusWords
  inverseMatches : cpu.mem.readSize .q ((poolRegion base).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  scopeAuthority : ScopedAuthority (scopeAt base cpu) authority

theorem work_slice (s : Cpu) : workRegion (layout s) = slice (stackRegion s) 320 960 := by
  unfold layout workRegion slice stackRegion
  congr 1
  bv_omega

theorem spill_slice (s : Cpu) : (layout s).spill = slice (stackRegion s) 0 320 := by
  simp [layout, slice, stackRegion]

theorem work_inside {base : Val} (c : Invocation base) (p : Val) :
    (workRegion (layout c.cpu)).Contains p → (stackRegion c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change 1280 ≤ 1336; decide) (by decide) p

theorem spill_inside {base : Val} (c : Invocation base) (p : Val) :
    (layout c.cpu).spill.Contains p → (stackRegion c.cpu).Contains p := by
  rw [spill_slice]
  exact slice_inside _ _ _ c.stackValid (by change 320 ≤ 1336; decide) (by decide) p

theorem layout_valid {base : Val} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.sourceValid, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change 1280 ≤ 1336; decide) (by decide)
  · exact fun p h => c.stackSource p ⟨work_inside c p h.2,h.1⟩
  · exact fun p h => c.stackSource p ⟨spill_inside c p h.1,h.2⟩
  · rw [spill_slice, work_slice]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 1280 ≤ 1336; decide) (by decide) (by decide)

theorem code_held {base : Val} (c : Invocation base) (r : Image) (i : Nat) (fit : i < byteLength r.bytes) :
    (scopeAt base c.cpu).protected (r.addr c.cpu + BitVec.ofNat 64 i) :=
  .inl (.inl ⟨r, caller_region_contains_offset _ (c.codeExtent r) i fit⟩)

theorem region_operand {base : Val} (c : Invocation base) (op : BlsG1Double.Operand) :
    (operandRegion (layout c.cpu) op).Valid ∧ CanRead (operandRegion (layout c.cpu) op) c.authority := by
  cases op with
  | input i =>
    exact ⟨inputSlot_valid (layout_valid c) i, fun p h => c.readSource p (inputSlot_inside (layout_valid c) i p h)⟩
  | temporary i =>
    exact ⟨workSlot_valid (layout_valid c) i, fun p h =>
      c.readStack p (work_inside c p (workSlot_inside (layout_valid c) i p h))⟩

theorem all_code_held {base : Val} (c : Invocation base) : ImageBorrow c.cpu (scopeAt base c.cpu) :=
  ⟨code_held c⟩

end Crypto.BlsG2Double.X86_64
