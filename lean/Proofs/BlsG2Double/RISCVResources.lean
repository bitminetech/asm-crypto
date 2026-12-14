import Proofs.BlsG2Double.RISCVSchedule
import Proofs.BlsG2Double.Representation
import Proofs.BlsFpMul.RISCVGrants

set_option autoImplicit false

namespace Crypto.BlsG2Double.RISCV64

open Crypto.RISCV64 (CPU Addr Memory Access)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

abbrev stackRegion := stack
abbrev poolRegion := constants
def extent (s : CPU) (r : Image) : Region := ⟨r.addr s,byteLength r.bytes+2⟩

def scopeAt (s : CPU) : BorrowScope where
  shared p := (∃ r, (extent s r).Contains p) ∨ (∃ op, (arithmeticPool s op).Contains p) ∨
    (pointRegion (layout s).source).Contains p
  exclusive p := (pointRegion (layout s).destination).Contains p ∨ (stackRegion s).Contains p

structure Resources (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  sourceValid : (pointRegion (layout cpu).source).Valid
  outputValid : (pointRegion (layout cpu).destination).Valid
  stackValid : (stackRegion cpu).Valid
  poolValid : (poolRegion cpu).Valid
  arithmeticValid : ∀ op, (arithmeticPool cpu op).Valid
  stackArithmetic : ∀ op, (stackRegion cpu).Disjoint (arithmeticPool cpu op)
  outArithmetic : ∀ op, (pointRegion (layout cpu).destination).Disjoint (arithmeticPool cpu op)
  readArithmetic : ∀ op, ReadWindow (arithmeticPool cpu op) cpu.mem
  arithmeticModulus : ∀ op, readWords cpu.mem (arithmeticPool cpu op).base = modulusWords
  codeValid : ∀ r, (extent cpu r).Valid
  stackSource : (stackRegion cpu).Disjoint (pointRegion (layout cpu).source)
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination)
  stackPool : (stackRegion cpu).Disjoint (poolRegion cpu)
  stackCode : ∀ r, (stackRegion cpu).Disjoint (extent cpu r)
  outPool : (pointRegion (layout cpu).destination).Disjoint (poolRegion cpu)
  outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (extent cpu r)
  aliases : (pointRegion (layout cpu).destination).Disjoint (pointRegion (layout cpu).source)
  readSource : ReadWindow (pointRegion (layout cpu).source) cpu.mem
  readStack : ReadWindow (stackRegion cpu) cpu.mem
  readPool : ReadWindow (poolRegion cpu) cpu.mem
  writeStack : WriteWindow (stackRegion cpu) cpu.mem
  writeOutput : WriteWindow (pointRegion (layout cpu).destination) cpu.mem
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  sourceAligned : (layout cpu).source.toNat % 8 = 0
  outputAligned : (layout cpu).destination.toNat % 8 = 0
  canonical : ∀ i, reduced (inputValue (layout cpu) cpu.mem i)
  modulusMatches : readWords cpu.mem (poolRegion cpu).base = modulusWords
  inverseMatches : cpu.mem.read64 ((poolRegion cpu).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Invocation (base : Addr) extends Resources base where
  permissions : ScopedPermissions (scopeAt cpu) cpu.mem

theorem spill_slice (s : CPU) : (layout s).spill = slice (stackRegion s) 0 384 := by
  simp [layout, stackRegion, stack, slice]

theorem work_slice (s : CPU) : workRegion (layout s) = slice (stackRegion s) 384 480 := by
  unfold workRegion layout stackRegion stack slice
  congr 1
  bv_omega

theorem work_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (workRegion (layout c.cpu)).Contains p → (stackRegion c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change 864 ≤ 896; decide) (by decide) p

theorem spill_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (layout c.cpu).spill.Contains p → (stackRegion c.cpu).Contains p := by
  rw [spill_slice]
  exact slice_inside _ _ _ c.stackValid (by change 384 ≤ 896; decide) (by decide) p

theorem layout_valid {base : Addr} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.sourceValid, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change 864 ≤ 896; decide) (by decide)
  · exact fun p h => c.stackSource p ⟨work_inside c p h.2,h.1⟩
  · exact fun p h => c.stackSource p ⟨spill_inside c p h.1,h.2⟩
  · rw [spill_slice,work_slice]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 864 ≤ 896; decide) (by decide) (by decide)

theorem holds_image {base : Addr} (c : Invocation base) : HoldsImage c.cpu (scopeAt c.cpu) :=
  ⟨fun r i h => .inl (.inl ⟨r, caller_region_contains_offset _ (c.codeValid r) i h⟩)⟩

end Crypto.BlsG2Double.RISCV64
