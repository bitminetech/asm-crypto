import Proofs.KzgCosetFft.ARMTransform
import Proofs.KzgCosetFft.Semantics

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.ARM64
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

structure ShiftEntry (base : Word) (s u : State) : Prop where
  pc : u.pc = shiftBase base
  stack : u.sp = localStack s
  vals : u.readReg64 .x0 = (args s).vals
  count : u.readReg64 .x1 = (args s).count
  source : u.readReg64 .x2 = (factorRegion base (backward s)).base
  inputs : (args s).Inputs u.mem
  link : u.readReg64 .lr = base + (if backward s then 104#64 else 60#64)
  live : u.status = .Running
  fixed : ∀ r ∈ fixedRegions base s, ∀ p, r.Contains p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  perm : ∀ p, (scope base s).protected p → u.mem.perm p = s.mem.perm p

variable {base : Word} {s u : State} (c : Invocation base s) (h : ShiftEntry base s u)

theorem shift_listed {r : Region} (hr : r ∈ shiftRegions base) : r ∈ fixedRegions base s := by
  simp [fixedRegions,hr]

theorem factor_listed (i : Bool) : factorRegion base i ∈ fixedRegions base s := by
  cases i <;> simp [fixedRegions]

include h
theorem ShiftEntry.factor_area : factorArea u = factorRegion base (backward s) := by
  unfold factorArea
  rw [h.source]
  rfl

theorem ShiftEntry.order : countArea u = (args s).length := by
  unfold countArea
  rw [h.count]
  rfl

theorem ShiftEntry.state : valuesArea (u.readReg64 .x0) (args s).n = poly s := by
  rw [h.vals]
  rfl

theorem ShiftEntry.stack_part : ShiftVals.ARM64.frameArea u = regionSlice (frame s) 0 160 := by
  unfold ShiftVals.ARM64.frameArea frame
  rw [h.stack,stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.sp - 96#64 - 160#64,160⟩ : Region) =
    ⟨s.sp - 256#64,160⟩
  rw [BitVec.sub_sub]
  rfl

include c
theorem ShiftEntry.stack_inside (p : Word) (hit : (ShiftVals.ARM64.frameArea u).Contains p) :
    (frame s).Contains p := by
  rw [h.stack_part] at hit
  exact regionSlice_inside _ _ _ c.frame_valid (by change 0 + 160 ≤ 256;decide) p hit

theorem ShiftEntry.stack_away (p : Word) (hit : (savedArea s).Contains p) :
    ¬ (ShiftVals.ARM64.frameArea u).Contains p := by
  rw [h.stack_part]
  exact fun q => regionSlices_disjoint (frame s) 0 160 160 96 c.frame_valid
    (by decide) (by change 160 + 96 ≤ 256;decide) p ⟨q,hit⟩

theorem ShiftEntry.block {r : Region} (l : r ∈ fixedRegions base s) (width : 32 ≤ r.bytes) :
    readLimbs u.mem r.base = readLimbs s.mem r.base := by
  apply block_read_same _ (c.fixedValid _ l) width
  intro p hit
  exact h.fixed _ l p hit

theorem ShiftEntry.factor_value :
    (readLimbs u.mem (factorArea u).base).value = factor (backward s) := by
  rw [h.factor_area,h.block c (factor_listed _) (by change 32 ≤ 32;decide)]
  exact c.factors _

theorem ShiftEntry.word {r : Region} (l : r ∈ fixedRegions base s) (i : Nat) (width : i + 8 ≤ r.bytes) :
    u.mem.read64 (r.base + BitVec.ofNat 64 i) = s.mem.read64 (r.base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have hit := caller_region_contains_offset _ (c.fixedValid _ l) (i+j.val) (by have := j.isLt;omega)
  exact h.fixed _ l _ hit

def shiftScope (base : Word) (s u : State) := ShiftVals.ARM64.scope (shiftBase base) u (args s).n

theorem ShiftEntry.use (p : Word) (hit : (shiftScope base s u).exclusive p) :
    (scope base s).exclusive p := by
  rcases hit with f | t
  · exact .inl (h.stack_inside c p f)
  · exact .inr (h.state ▸ t)


theorem ShiftEntry.protect (p : Word) (hit : (shiftScope base s u).protected p) :
    (scope base s).protected p := by
  rcases hit with shared | used
  · rcases shared with (f | n) | ⟨r,l,y⟩
    · exact .inl ⟨_,factor_listed _,h.factor_area ▸ f⟩
    · exact .inl ⟨_,order_listed,h.order ▸ n⟩
    · exact .inl ⟨_,shift_listed l,y⟩
  · exact .inr (h.use c p used)

end Crypto.Kzg.CosetFft.ARM64
