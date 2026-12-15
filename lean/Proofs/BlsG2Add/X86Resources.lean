import Proofs.BlsG2Add.X86Entry
import Proofs.BlsG2Add.Representation
import Proofs.BlsG2Double.X86Resources

set_option autoImplicit false
set_option maxRecDepth 13000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.BlsG2Double (pointRegion)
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

def stackRegion (s : Cpu) : Region := ⟨s.regs.get .rsp-2456#64,2456⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩
def poolRegion (base : Val) : Region :=
  BlsG2Double.X86_64.poolRegion (base + BitVec.ofInt 64 x86DoubleDelta)
def arithmeticPool (base : Val) := BlsG2Double.X86_64.arithmeticPool (base + BitVec.ofInt 64 x86DoubleDelta)

def oneRegion (base : Val) : Region := ⟨base + BitVec.ofInt 64 x86MontgomeryOneDelta,48⟩
def imageRegion (s : Cpu) (r : Image) : Region := ⟨r.addr s, byteLength r.bytes⟩

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ image, (imageRegion s image).Contains p) ∨ (∃ op, (arithmeticPool base op).Contains p) ∨
    (oneRegion base).Contains p ∨ (linkRegion s).Contains p ∨
    (∃ side, (pointRegion (source (layout s) side)).Contains p)
  exclusive p := (pointRegion (layout s).destination).Contains p ∨ (stackRegion s).Contains p

abbrev CanRead (r : Region) (a : Authority) := ∀ p, r.Contains p → canonical p = true ∧ a.readable p
abbrev CanWrite (r : Region) (a : Authority) := ∀ p, r.Contains p → canonical p = true ∧ a.writable p

structure Resources (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : ∀ r : Image, loaded r.bytes (r.addr cpu) cpu
  codeExtent : ∀ r, (imageRegion cpu r).Valid
  executeCode : ∀ r : Image, ∀ i < byteLength r.bytes,
    canonical (r.addr cpu + BitVec.ofNat 64 i) = true ∧ authority.executable (r.addr cpu + BitVec.ofNat 64 i)
  sourceValid : ∀ side, (pointRegion (source (layout cpu) side)).Valid
  outputValid : (pointRegion (layout cpu).destination).Valid
  stackValid : (stackRegion cpu).Valid
  poolValid : (poolRegion base).Valid
  linkValid : (linkRegion cpu).Valid
  arithmeticValid : ∀ op, (arithmeticPool base op).Valid
  stackArithmetic : ∀ op, (stackRegion cpu).Disjoint (arithmeticPool base op)
  outArithmetic : ∀ op, (pointRegion (layout cpu).destination).Disjoint (arithmeticPool base op)
  readArithmetic : ∀ op, CanRead (arithmeticPool base op) authority
  arithmeticModulus : ∀ op, readWords (byteView cpu.mem) (arithmeticPool base op).base = modulusWords
  stackSource : ∀ side, (stackRegion cpu).Disjoint (pointRegion (source (layout cpu) side))
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination)
  stackLink : (stackRegion cpu).Disjoint (linkRegion cpu)
  stackPool : (stackRegion cpu).Disjoint (poolRegion base)
  stackCode : ∀ r, (stackRegion cpu).Disjoint (imageRegion cpu r)
  outLink : (pointRegion (layout cpu).destination).Disjoint (linkRegion cpu)
  outPool : (pointRegion (layout cpu).destination).Disjoint (poolRegion base)
  outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (imageRegion cpu r)
  disjoint : ∀ side, (pointRegion (layout cpu).destination).Disjoint (pointRegion (source (layout cpu) side))
  readSource : ∀ side, CanRead (pointRegion (source (layout cpu) side)) authority
  readStack : CanRead (stackRegion cpu) authority
  readPool : CanRead (poolRegion base) authority
  readLink : CanRead (linkRegion cpu) authority
  writeStack : CanWrite (stackRegion cpu) authority
  writeOutput : CanWrite (pointRegion (layout cpu).destination) authority
  alignedSource : ∀ side, (source (layout cpu) side).toNat % 8 = 0
  alignedOutput : (layout cpu).destination.toNat % 8 = 0
  alignedStack : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (linkRegion cpu).base) = true
  calleeCanonical : ∀ stage ∈ projections ++ generic, canonical (calleeAddress base stage) = true
  doubleCanonical : canonical (base + BitVec.ofInt 64 x86DoubleDelta) = true
  doubleReturnCanonical : canonical (base+1260#64) = true
  resumeCanonical : ∀ offset ∈ x86Calls, canonical (resume base offset) = true
  canonicalInput : ∀ side i, reduced (inputValue (layout cpu) (byteView cpu.mem) side i)
  modulusMatches : readWords (byteView cpu.mem) (poolRegion base).base = modulusWords
  inverseMatches : cpu.mem.readSize .q ((poolRegion base).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (oneRegion base).Valid
  readOne : CanRead (oneRegion base) authority
  stackOne : (stackRegion cpu).Disjoint (oneRegion base)
  outOne : (pointRegion (layout cpu).destination).Disjoint (oneRegion base)
  oneMatches : (readWords (byteView cpu.mem) (oneRegion base).base).value = 2^384%modulus
structure Invocation (base : Val) extends Resources base where
  codeRights : ∀ r : Image, CodeAuthority r.bytes (r.addr cpu) authority
  wx : ∀ p, authority.executable p → ¬authority.writable p
  scopeAuthority : ScopedAuthority (scopeAt base cpu) authority

theorem work_slice (s : Cpu) : workRegion (layout s) = slice (stackRegion s) 1344 1056 := by
  unfold layout workRegion slice stackRegion
  congr 1
  bv_omega

theorem spill_slice (s : Cpu) : (layout s).spill = slice (stackRegion s) 1016 328 := by
  change Region.mk (s.regs.get .rsp - 1440#64) 328 = Region.mk (s.regs.get .rsp - 2456#64 + 1016#64) 328
  apply congrArg (fun p => Region.mk p 328)
  bv_omega

theorem work_inside {base : Val} (c : Invocation base) (p : Val) :
    (workRegion (layout c.cpu)).Contains p → (stackRegion c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change 2400 ≤ 2456; decide) (by decide) p

theorem spill_inside {base : Val} (c : Invocation base) (p : Val) :
    (layout c.cpu).spill.Contains p → (stackRegion c.cpu).Contains p := by
  rw [spill_slice]
  exact slice_inside _ _ _ c.stackValid (by change 1344 ≤ 2456; decide) (by decide) p

theorem layout_valid {base : Val} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.sourceValid, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change 2400 ≤ 2456; decide) (by decide)
  · exact fun side p h => c.stackSource side p ⟨work_inside c p h.2,h.1⟩
  · exact fun side p h => c.stackSource side p ⟨spill_inside c p h.1,h.2⟩
  · rw [spill_slice, work_slice]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 2400 ≤ 2456; decide) (by decide) (by decide)

theorem code_held {base : Val} (c : Invocation base) (r : Image) (i : Nat) (fit : i < byteLength r.bytes) :
    (scopeAt base c.cpu).protected (r.addr c.cpu + BitVec.ofNat 64 i) :=
  .inl (.inl ⟨r, caller_region_contains_offset _ (c.codeExtent r) i fit⟩)

theorem region_operand {base : Val} (c : Invocation base) (op : Operand) :
    (operandRegion (layout c.cpu) op).Valid ∧ CanRead (operandRegion (layout c.cpu) op) c.authority := by
  cases op with
  | first i =>
    exact ⟨inputSlot_valid (layout_valid c) false i, fun p h => c.readSource false p (inputSlot_inside (layout_valid c) false i p h)⟩
  | second i =>
    exact ⟨inputSlot_valid (layout_valid c) true i, fun p h => c.readSource true p (inputSlot_inside (layout_valid c) true i p h)⟩
  | temporary i =>
    exact ⟨workSlot_valid (layout_valid c) i, fun p h =>
      c.readStack p (work_inside c p (workSlot_inside (layout_valid c) i p h))⟩

theorem all_code_held {base : Val} (c : Invocation base) : ImageBorrow c.cpu (scopeAt base c.cpu) :=
  ⟨code_held c⟩

end Crypto.BlsG2Add.X86_64
