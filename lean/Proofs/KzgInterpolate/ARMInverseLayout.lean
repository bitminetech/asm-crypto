import Proofs.KzgInterpolate.ARMShiftRun
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.Interpolate.ARM64
open Arm64 (State)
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
open Crypto.Kzg.ShiftVals.ARM64 (factorArea countArea)

open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Baseline (CallAccess)
def immutable (base : Word) (s : State) : List Region :=
  codeRegion base :: Crypto.KzgBitReversal.ARM64.codeRegion (reversalBase base) ::
  input base arm64ReversalOrderDelta :: input base arm64ReversalStrideDelta ::
  Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions (rootsBase base) (rootsEntry base s) ++ (fftRegions base ++
    [shiftInput s] ++ suffixRegions base)

def staticRegion (base : Word) (s : State) (p : Word) := ∃ r ∈ immutable base s, r.Contains p

def fullScope (base : Word) (s : State) := promoted (scope base s) (inverseSlot s)

variable {base : Word} {s u : State}

theorem input_listed : shiftInput s ∈ fixedRegions base s := by simp [fixedRegions]
theorem slot_held {p : Word} (hit : (inverseSlot s).Contains p) : (scope base s).protected p :=
  .inl ⟨_,factor_listed,hit⟩

theorem immutable_list {r : Region} (l : r ∈ immutable base s) : r ∈ fixedRegions base s := by
  simp only [immutable,fixedRegions,List.mem_append,List.mem_cons,List.not_mem_nil] at l ⊢
  grind only

theorem suffix_immutable {r : Region} (l : r ∈ suffixRegions base) : r ∈ immutable base s := by
  simp only [immutable,List.mem_cons,List.mem_append,l]
  simp

theorem static_held {p : Word} (hit : staticRegion base s p) : (scope base s).shared p := by
  obtain ⟨r,l,h⟩ := hit
  exact ⟨r,immutable_list l,h⟩

theorem immutable_hit {p : Word} {r : Region} (l : r ∈ immutable base s) (h : r.Contains p) :
    staticRegion base s p := ⟨r,l,h⟩

theorem static_or_slot {p : Word} (hit : (scope base s).shared p) :
    staticRegion base s p ∨ (inverseSlot s).Contains p := by
  obtain ⟨r,l,h⟩ := hit
  have cases : r ∈ immutable base s ∨ r = inverseSlot s := by
    simp only [immutable,fixedRegions,List.mem_append,List.mem_cons,List.not_mem_nil] at l ⊢
    grind only
  exact cases.elim (fun mem => .inl (immutable_hit mem h)) (fun eq => .inr (eq ▸ h))

structure Basis (base : Word) (s : State) : Prop where
  extent : (⟨(table s).base,2080⟩ : Region).Valid
  aligned : (inverseSlot s).base.toNat % 8 = 0
  source : (shiftInput s).base.toNat % 8 = 0
  canonical : residue s.mem (shiftInput s).base < modulus
  disjoint : ∀ p, (inverseSlot s).Contains p → ¬staticRegion base s p
  write : ∀ p, (inverseSlot s).Contains p → s.mem.canWrite p 1 = true

structure InverseEntry (base : Word) (s u : State) : Prop where
  pc : u.pc = invertBase base
  stack : u.sp = localStack s
  src : u.readReg64 .x0 = (shiftInput s).base
  dst : u.readReg64 .x1 = (inverseSlot s).base
  vals : u.readReg64 .x19 = (poly s).base
  roots : u.readReg64 .x20 = (table s).base
  answer : Answer (poly s) (table s) s.mem u.mem
  link : u.readReg64 .lr = base + 100#64
  live : u.status = .Running
  fixed : ∀ p, (scope base s).shared p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  perm : ∀ p, (scope base s).protected p → u.mem.perm p = s.mem.perm p


variable (c : Invocation base s) (h : InverseEntry base s u)
include h
theorem InverseEntry.cell {r : Region} (l : r ∈ fixedRegions base s) (p : Word) (hit : r.Contains p) :
    u.mem.cells p = s.mem.cells p := h.fixed p ⟨_,l,hit⟩
include c
theorem InverseEntry.block {r : Region} (l : r ∈ fixedRegions base s) (width : 32 ≤ r.bytes) :
    readLimbs u.mem r.base = readLimbs s.mem r.base := by
  apply block_read_same _ (c.fixedValid _ l) width
  intro p hit
  exact h.cell l p hit

theorem InverseEntry.word {r : Region} (l : r ∈ fixedRegions base s) (i : Nat) (width : i + 8 ≤ r.bytes) :
    u.mem.read64 (r.base + BitVec.ofNat 64 i) = s.mem.read64 (r.base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have hit := caller_region_contains_offset _ (c.fixedValid _ l) (i+j.val) (by have := j.isLt;omega)
  exact h.cell l _ hit

end Crypto.Kzg.Interpolate.ARM64
