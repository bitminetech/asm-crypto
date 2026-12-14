import Proofs.BlsG1AddAffine.RISCVSchedule
import Proofs.BlsG1AddAffine.RISCVEntry
import Proofs.BlsG1Double.Representation
import Proofs.BlsG1AddAffine.MemoryPlan
import Proofs.BlsFpMul.RISCVGrants

set_option autoImplicit false

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.BlsG1Double (Operation)

open Crypto.RISCV64 (CPU Addr Memory Access)
open Crypto.BlsG1Double (pointRegion)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def layout (s : CPU) : Layout :=
  ⟨s.reg 10, s.reg 11, s.reg 12, s.reg 2-736#64, ⟨s.reg 2-816#64,80⟩⟩

def stackRegion (s : CPU) : Region := ⟨s.reg 2-1408#64,1408⟩
def poolRegion (s : CPU) : Operation → Region
  | .add => ⟨s.pc+42040#64,48⟩
  | .sub => ⟨s.pc+42448#64,48⟩
  | .mul => ⟨s.pc+44976#64,56⟩
def oneRegion (s : CPU) : Region := ⟨s.pc+37696#64,48⟩
def extent (s : CPU) (r : Image) : Region := ⟨r.addr s,byteLength r.bytes+2⟩

def scopeAt (s : CPU) : BorrowScope where
  shared p := (∃ r, (extent s r).Contains p) ∨ ((∃ op, (poolRegion s op).Contains p) ∨ (oneRegion s).Contains p) ∨
    ((∃ second, (inputRegion (layout s) second).Contains p) ∧ ¬(pointRegion (layout s).destination).Contains p)
  exclusive p := (pointRegion (layout s).destination).Contains p ∨ (stackRegion s).Contains p

abbrev ReadWindow (r : Region) (m : Memory) :=
  ∀ i, i % 8 = 0 → i+8 ≤ r.bytes → (Access.read (r.base+BitVec.ofNat 64 i) .double).permitted m = true

abbrev WriteWindow (r : Region) (m : Memory) :=
  ∀ i, i % 8 = 0 → i+8 ≤ r.bytes → (Access.write (r.base+BitVec.ofNat 64 i) .double).permitted m = true

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  permissions : ScopedPermissions (scopeAt cpu) cpu.mem
  sourceValid : ∀ second, (inputRegion (layout cpu) second).Valid
  outputValid : (pointRegion (layout cpu).destination).Valid
  stackValid : (stackRegion cpu).Valid
  poolValid : ∀ op, (poolRegion cpu op).Valid
  oneValid : (oneRegion cpu).Valid
  codeValid : ∀ r, (extent cpu r).Valid
  stackSource : ∀ second, (stackRegion cpu).Disjoint (inputRegion (layout cpu) second)
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination)
  stackPool : ∀ op, (stackRegion cpu).Disjoint (poolRegion cpu op)
  stackOne : (stackRegion cpu).Disjoint (oneRegion cpu)
  stackCode : ∀ r, (stackRegion cpu).Disjoint (extent cpu r)
  outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (poolRegion cpu op)
  outOne : (pointRegion (layout cpu).destination).Disjoint (oneRegion cpu)
  outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (extent cpu r)
  aliases : (layout cpu).destination = (layout cpu).first ∨
    (pointRegion (layout cpu).destination).Disjoint (inputRegion (layout cpu) false)
  outputAffine : (pointRegion (layout cpu).destination).Disjoint (inputRegion (layout cpu) true)
  readSource : ∀ second, ReadWindow (inputRegion (layout cpu) second) cpu.mem
  readStack : ReadWindow (stackRegion cpu) cpu.mem
  readPool : ∀ op, ReadWindow (poolRegion cpu op) cpu.mem
  readOne : ReadWindow (oneRegion cpu) cpu.mem
  writeStack : WriteWindow (stackRegion cpu) cpu.mem
  writeOutput : WriteWindow (pointRegion (layout cpu).destination) cpu.mem
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  sourceAligned : ∀ second, (source (layout cpu) second).toNat % 8 = 0
  outputAligned : (layout cpu).destination.toNat % 8 = 0
  canonical : ∀ side i, inputValue (layout cpu) cpu.mem side i < modulus
  oneMatches : (readWords cpu.mem (oneRegion cpu).base).value = 2^384 % modulus
  modulusMatches : ∀ op, readWords cpu.mem (poolRegion cpu op).base = modulusWords
  inverseMatches : cpu.mem.read64 ((poolRegion cpu .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem spill_slice (s : CPU) : (layout s).spill = slice (stackRegion s) 592 80 := by
  have fixed (x : Addr) : x-816#64 = x-1408#64+592#64 := by bv_omega
  unfold layout stackRegion slice
  rw [fixed]

theorem work_slice (s : CPU) : workRegion (layout s) = slice (stackRegion s) 672 624 := by
  unfold workRegion layout stackRegion slice
  have fixed (x : Addr) : x-736#64 = x-1408#64+672#64 := by bv_omega
  rw [fixed]

theorem work_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (workRegion (layout c.cpu)).Contains p → (stackRegion c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change 1296≤1408; decide) (by decide) p

theorem spill_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (layout c.cpu).spill.Contains p → (stackRegion c.cpu).Contains p := by
  rw [spill_slice]
  exact slice_inside _ _ _ c.stackValid (by change 672≤1408; decide) (by decide) p

theorem layout_valid {base : Addr} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.sourceValid, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change 1296≤1408; decide) (by decide)
  · exact fun second p h => c.stackSource second p ⟨work_inside c p h.2,h.1⟩
  · exact fun second p h => c.stackSource second p ⟨spill_inside c p h.1,h.2⟩
  · rw [spill_slice,work_slice]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 1296≤1408; decide) (by decide) (by decide)

theorem holds_image {base : Addr} (c : Invocation base) : HoldsImage c.cpu (scopeAt c.cpu) :=
  ⟨fun r i h => .inl (.inl ⟨r, caller_region_contains_offset _ (c.codeValid r) i h⟩)⟩

end Crypto.BlsG1AddAffine.RISCV64
