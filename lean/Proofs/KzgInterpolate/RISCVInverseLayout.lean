import Proofs.KzgInterpolate.RISCVShiftRun
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.Interpolate.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.ShiftVals (valuesArea valueArea)
open Crypto.Kzg.ShiftVals.RISCV64 (factorArea countArea)

open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Baseline (CallAccess)
def immutable (base : Addr) (s : CPU) : List Region :=
  [⟨inputAddress base riscvReversalOrderDelta, 8⟩, ⟨inputAddress base riscvReversalStrideDelta, 8⟩] ++
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.constants (rootsBase base)
      (rootsReferenceCpu base s) ++ (fftRegions base ++
    [shiftInput s] ++ suffixRegions base)

def staticRegion (base : Addr) (s : CPU) (p : Addr) : Prop :=
  (codeRegion base).Contains p ∨ (reversalRegion base).Contains p ∨
    (∃ tag, (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (rootsBase base) tag).Contains p) ∨
    (∃ area ∈ immutable base s, area.Contains p)

def fullScope (base : Addr) (s : CPU) := promoted (scope base s) (inverseSlot s)

variable {base : Addr} {s u : CPU}

theorem input_listed : shiftInput s ∈ constants base s := by simp [constants]
theorem slot_held {p : Addr} (hit : (inverseSlot s).Contains p) : (scope base s).protected p :=
  .inl (.inr (.inr (.inr ⟨_,factor_listed,hit⟩)))

theorem immutable_list {r : Region} (l : r ∈ immutable base s) : r ∈ constants base s := by
  simp only [immutable,constants,List.mem_append,List.mem_cons,List.not_mem_nil] at l ⊢
  grind only

theorem suffix_immutable {r : Region} (l : r ∈ suffixRegions base) : r ∈ immutable base s := by
  simp only [immutable,List.mem_cons,List.mem_append,l]
  simp

theorem static_held {p : Addr} (hit : staticRegion base s p) : (scope base s).shared p := by
  rcases hit with w | b | t | ⟨r,l,h⟩
  · exact .inl w
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl t))
  · exact .inr (.inr (.inr ⟨r,immutable_list l,h⟩))

theorem immutable_hit {p : Addr} {r : Region} (l : r ∈ immutable base s) (h : r.Contains p) :
    staticRegion base s p := .inr (.inr (.inr ⟨r,l,h⟩))

theorem static_or_slot {p : Addr} (hit : (scope base s).shared p) :
    staticRegion base s p ∨ (inverseSlot s).Contains p := by
  rcases hit with w | b | t | ⟨r,l,h⟩
  · exact .inl (.inl w)
  · exact .inl (.inr (.inl b))
  · exact .inl (.inr (.inr (.inl t)))
  have cases : r ∈ immutable base s ∨ r = inverseSlot s := by
    simp only [immutable,constants,List.mem_append,List.mem_cons,List.not_mem_nil] at l ⊢
    grind only
  exact cases.elim (fun mem => .inl (immutable_hit mem h)) (fun eq => .inr (eq ▸ h))

structure Basis (base : Addr) (s : CPU) : Prop where
  extent : (⟨(table s).base,2080⟩ : Region).Valid
  aligned : (inverseSlot s).base.toNat % 8 = 0
  source : (shiftInput s).base.toNat % 8 = 0
  canonical : residue s.mem (shiftInput s).base < modulus
  disjoint : ∀ p, (inverseSlot s).Contains p → ¬staticRegion base s p
  write : ∀ p, (inverseSlot s).Contains p → s.mem.canWrite p 1 = true

structure InverseEntry (base : Addr) (s u : CPU) : Prop where
  pc : u.pc = invertBase base
  stack : u.reg 2#5 = s.reg 2#5 - 112#64
  src : u.reg 10#5 = (shiftInput s).base
  dst : u.reg 11#5 = (inverseSlot s).base
  vals : u.reg 9#5 = (poly s).base
  roots : u.reg 18#5 = (table s).base
  answer : Answer (poly s) (table s) s.mem u.mem
  link : u.reg 1#5 = base + 108#64
  fixed : ∀ p, (scope base s).shared p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  write : ∀ p, (scope base s).protected p → s.mem.canWrite p 1 = true → u.mem.canWrite p 1 = true


variable (c : Invocation base s) (h : InverseEntry base s u)
include h
theorem InverseEntry.cell {r : Region} (l : r ∈ constants base s) (p : Addr) (hit : r.Contains p) :
    u.mem.cells p = s.mem.cells p := h.fixed p (.inr (.inr (.inr ⟨_,l,hit⟩)))
include c
theorem InverseEntry.block {r : Region} (l : r ∈ constants base s) (width : 32 ≤ r.bytes) :
    readLimbs u.mem r.base = readLimbs s.mem r.base := by
  apply block_read_same _ (c.poolValid _ l) width
  intro p hit
  exact h.cell l _ hit

theorem InverseEntry.word {r : Region} (l : r ∈ constants base s) (i : Nat) (width : i + 8 ≤ r.bytes) :
    u.mem.read64 (r.base + BitVec.ofNat 64 i) = s.mem.read64 (r.base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have hit := caller_region_contains_offset _ (c.poolValid _ l) (i+j.val) (by have := j.isLt;omega)
  exact h.cell l _ hit

end Crypto.Kzg.Interpolate.RISCV64
