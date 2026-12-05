import Proofs.BlsG1Double.RISCVSchedule
import Proofs.BlsG1Double.RISCVEntry
import Proofs.BlsG1Double.Representation
import Proofs.BlsFpMul.RISCVGrants

set_option autoImplicit false

namespace Crypto.BlsG1Double.RISCV64

open Crypto.RISCV64 (CPU Addr Memory Access)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def layout (s : CPU) : Layout :=
  ⟨s.reg 11, s.reg 10, s.reg 2-592#64, ⟨s.reg 2-672#64,80⟩⟩

def stackRegion (s : CPU) : Region := ⟨s.reg 2-672#64,672⟩
def poolRegion (s : CPU) : Region := ⟨s.pc+38696#64,56⟩
def extent (s : CPU) (r : Image) : Region := ⟨r.addr s,byteLength r.bytes+2⟩

def scopeAt (s : CPU) : BorrowScope where
  shared p := (∃ r, (extent s r).Contains p) ∨ (poolRegion s).Contains p ∨
    ((pointRegion (layout s).source).Contains p ∧ ¬(pointRegion (layout s).destination).Contains p)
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
  sourceValid : (pointRegion (layout cpu).source).Valid
  outputValid : (pointRegion (layout cpu).destination).Valid
  stackValid : (stackRegion cpu).Valid
  poolValid : (poolRegion cpu).Valid
  codeValid : ∀ r, (extent cpu r).Valid
  stackSource : (stackRegion cpu).Disjoint (pointRegion (layout cpu).source)
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination)
  stackPool : (stackRegion cpu).Disjoint (poolRegion cpu)
  stackCode : ∀ r, (stackRegion cpu).Disjoint (extent cpu r)
  outPool : (pointRegion (layout cpu).destination).Disjoint (poolRegion cpu)
  outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (extent cpu r)
  aliases : (layout cpu).destination = (layout cpu).source ∨
    (pointRegion (layout cpu).destination).Disjoint (pointRegion (layout cpu).source)
  readSource : ReadWindow (pointRegion (layout cpu).source) cpu.mem
  readStack : ReadWindow (stackRegion cpu) cpu.mem
  readPool : ReadWindow (poolRegion cpu) cpu.mem
  writeStack : WriteWindow (stackRegion cpu) cpu.mem
  writeOutput : WriteWindow (pointRegion (layout cpu).destination) cpu.mem
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  sourceAligned : (layout cpu).source.toNat % 8 = 0
  outputAligned : (layout cpu).destination.toNat % 8 = 0
  canonical : ∀ i, inputValue (layout cpu) cpu.mem i < modulus
  modulusMatches : readWords cpu.mem (poolRegion cpu).base = modulusWords
  inverseMatches : cpu.mem.read64 ((poolRegion cpu).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem spill_slice (s : CPU) : (layout s).spill = slice (stackRegion s) 0 80 := by
  simp [layout, stackRegion, slice]

theorem work_slice (s : CPU) : workRegion (layout s) = slice (stackRegion s) 80 480 := by
  unfold workRegion layout stackRegion slice
  congr 1
  bv_omega

theorem work_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (workRegion (layout c.cpu)).Contains p → (stackRegion c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change 560≤672; decide) (by decide) p

theorem spill_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (layout c.cpu).spill.Contains p → (stackRegion c.cpu).Contains p := by
  rw [spill_slice]
  exact slice_inside _ _ _ c.stackValid (by change 80≤672; decide) (by decide) p

theorem layout_valid {base : Addr} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.sourceValid, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change 560≤672; decide) (by decide)
  · exact fun p h => c.stackSource p ⟨work_inside c p h.2,h.1⟩
  · exact fun p h => c.stackSource p ⟨spill_inside c p h.1,h.2⟩
  · rw [spill_slice,work_slice]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 560≤672; decide) (by decide) (by decide)

theorem holds_image {base : Addr} (c : Invocation base) : HoldsImage c.cpu (scopeAt c.cpu) :=
  ⟨fun r i h => .inl (.inl ⟨r, caller_region_contains_offset _ (c.codeValid r) i h⟩)⟩

end Crypto.BlsG1Double.RISCV64
