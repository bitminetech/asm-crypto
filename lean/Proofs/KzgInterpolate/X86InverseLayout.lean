import Proofs.KzgInterpolate.X86ShiftRun
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.Interpolate.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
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
open Crypto.Kzg.ShiftVals.X86_64 (factorArea countArea)

open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Baseline (CallAccess)
def immutable (profile : Profile) (base : Val) (s : Cpu) : List Region :=
  incoming s :: codeRegion profile base :: Crypto.KzgBitReversal.X86_64.codeRegion (reversalBase profile base) ::
    orderRegion profile base :: strideRegion profile base ::
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions (rootsBase profile base) (rootsReferenceCpu profile base s)).drop 1 ++ (fftRegions profile base ++
    [shiftInput s] ++ suffixRegions profile base)

def staticRegion (profile : Profile) (base : Val) (s : Cpu) (p : Val) := ∃ r ∈ immutable profile base s, r.Contains p

def fullScope (profile : Profile) (base : Val) (s : Cpu) := promoted (scope profile base s) (inverseSlot s)

variable {profile : Profile} {base : Val} {s u : Cpu}

theorem input_listed : shiftInput s ∈ fixedRegions profile base s := by simp [fixedRegions]
theorem slot_held {p : Val} (hit : (inverseSlot s).Contains p) : (scope profile base s).protected p :=
  .inl ⟨_,factor_listed,hit⟩

theorem immutable_list {r : Region} (l : r ∈ immutable profile base s) : r ∈ fixedRegions profile base s := by
  simp only [immutable,fixedRegions,List.mem_append,List.mem_cons,List.not_mem_nil] at l ⊢
  grind only

theorem suffix_immutable {r : Region} (l : r ∈ suffixRegions profile base) : r ∈ immutable profile base s := by
  simp only [immutable,List.mem_cons,List.mem_append,l]
  simp

theorem static_held {p : Val} (hit : staticRegion profile base s p) : (scope profile base s).shared p := by
  obtain ⟨r,l,h⟩ := hit
  exact ⟨r,immutable_list l,h⟩

theorem immutable_hit {p : Val} {r : Region} (l : r ∈ immutable profile base s) (h : r.Contains p) :
    staticRegion profile base s p := ⟨r,l,h⟩

theorem static_or_slot {p : Val} (hit : (scope profile base s).shared p) :
    staticRegion profile base s p ∨ (inverseSlot s).Contains p := by
  obtain ⟨r,l,h⟩ := hit
  have cases : r ∈ immutable profile base s ∨ r = inverseSlot s := by
    simp only [immutable,fixedRegions,List.mem_append,List.mem_cons,List.not_mem_nil] at l ⊢
    grind only
  exact cases.elim (fun mem => .inl (immutable_hit mem h)) (fun eq => .inr (eq ▸ h))

structure Basis (profile : Profile) (base : Val) (s : Cpu) : Prop where
  extent : (⟨(table s).base,2080⟩ : Region).Valid
  aligned : (inverseSlot s).base.toNat % 8 = 0
  source : (shiftInput s).base.toNat % 8 = 0
  canonical : residue (byteView s.mem) (shiftInput s).base < modulus
  disjoint : ∀ p, (inverseSlot s).Contains p → ¬staticRegion profile base s p

structure InverseEntry (profile : Profile) (base : Val) (s u : Cpu) : Prop where
  pc : u.rip = invertBase profile base
  stack : u.regs.get .rsp = childStack s
  src : u.regs.get .rdi = (shiftInput s).base
  dst : u.regs.get .rsi = (inverseSlot s).base
  vals : u.regs.get .rbx = (poly s).base
  roots : u.regs.get .rbp = (table s).base
  answer : Answer (poly s) (table s) (byteView s.mem) (byteView u.mem)
  link : u.mem.readSize .q (u.regs.get .rsp) = base + 100#64
  live : u.ms = none
  fixed : ∀ p, (scope profile base s).shared p → u.mem.read p = s.mem.read p

variable (c : Invocation profile base s) (h : InverseEntry profile base s u)
include h
theorem InverseEntry.cell {r : Region} (l : r ∈ fixedRegions profile base s) (p : Val) (hit : r.Contains p) :
    u.mem.read p = s.mem.read p := h.fixed p ⟨_,l,hit⟩
include c
theorem InverseEntry.block {r : Region} (l : r ∈ fixedRegions profile base s) (width : 32 ≤ r.bytes) :
    readLimbs (byteView u.mem) r.base = readLimbs (byteView s.mem) r.base := by
  apply block_read_same _ (c.fixedValid _ l) width
  intro p hit
  exact Crypto.Kzg.FrPow.X86_64.same_cell_of_read (h.cell l p hit)

theorem InverseEntry.word {r : Region} (l : r ∈ fixedRegions profile base s) (i : Nat) (width : i + 8 ≤ r.bytes) :
    (byteView u.mem).read64 (r.base + BitVec.ofNat 64 i) = (byteView s.mem).read64 (r.base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have hit := caller_region_contains_offset _ (c.fixedValid _ l) (i+j.val) (by have := j.isLt;omega)
  exact Crypto.Kzg.FrPow.X86_64.same_cell_of_read (h.cell l _ hit)

end Crypto.Kzg.Interpolate.X86_64
