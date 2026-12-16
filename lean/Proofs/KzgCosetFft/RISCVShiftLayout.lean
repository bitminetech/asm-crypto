import Proofs.KzgCosetFft.RISCVTransform
import Proofs.KzgCosetFft.Semantics

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.RISCV64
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

structure ShiftEntry (base : Addr) (s u : CPU) : Prop where
  pc : u.pc = shiftBase base
  stack : u.reg 2#5 = s.reg 2#5 - 112#64
  vals : u.reg 10#5 = (args s).vals
  count : u.reg 11#5 = (args s).count
  source : u.reg 12#5 = (factorRegion base (backward s)).base
  inputs : (args s).Inputs u.mem
  link : u.reg 1#5 = base + (if backward s then 90#64 else 56#64)
  fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  write : ∀ p, (scope base s).protected p → s.mem.canWrite p 1 = true → u.mem.canWrite p 1 = true

variable {base : Addr} {s u : CPU} (c : Invocation base s) (h : ShiftEntry base s u)

theorem shift_listed {r : Region} (hr : r ∈ shiftRegions base) : r ∈ constants base s := by
  simp [constants,hr]

theorem factor_listed (i : Bool) : factorRegion base i ∈ constants base s := by
  cases i <;> simp [constants]

include h
theorem ShiftEntry.factor_area : factorArea u = factorRegion base (backward s) := by
  unfold factorArea
  rw [h.source]
  rfl

theorem ShiftEntry.order : countArea u = (args s).length := by
  unfold countArea
  rw [h.count]
  rfl

theorem ShiftEntry.state : valuesArea (u.reg 10#5) (args s).n = poly s := by
  rw [h.vals]
  rfl

theorem ShiftEntry.stack_part : ShiftVals.RISCV64.stackArea u = regionSlice (frame s) 0 256 := by
  unfold ShiftVals.RISCV64.stackArea frame
  rw [h.stack,stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.reg 2#5 - 112#64 - 256#64,256⟩ : Region) =
    ⟨s.reg 2#5 - 368#64,256⟩
  rw [BitVec.sub_sub]
  rfl

include c
theorem ShiftEntry.stack_inside (p : Addr) (hit : (ShiftVals.RISCV64.stackArea u).Contains p) :
    (frame s).Contains p := by
  rw [h.stack_part] at hit
  exact regionSlice_inside _ _ _ c.frame_valid (by change 0 + 256 ≤ 368;decide) p hit

theorem ShiftEntry.stack_away (p : Addr) (hit : (saves s).Contains p) :
    ¬ (ShiftVals.RISCV64.stackArea u).Contains p := by
  rw [h.stack_part]
  exact fun q => regionSlices_disjoint (frame s) 0 256 256 112 c.frame_valid
    (by decide) (by change 256 + 112 ≤ 368;decide) p ⟨q,hit⟩

theorem ShiftEntry.block {r : Region} (l : r ∈ constants base s) (width : 32 ≤ r.bytes) :
    readLimbs u.mem r.base = readLimbs s.mem r.base := by
  apply block_read_same _ (c.poolValid _ l) width
  intro p hit
  exact h.fixed p (.inr (.inr (.inr ⟨_,l,hit⟩)))

theorem ShiftEntry.factor_value :
    (readLimbs u.mem (factorArea u).base).value = factor (backward s) := by
  rw [h.factor_area,h.block c (factor_listed _) (by change 32 ≤ 32;decide)]
  exact c.factors _

theorem ShiftEntry.word {r : Region} (l : r ∈ constants base s) (i : Nat) (width : i + 8 ≤ r.bytes) :
    u.mem.read64 (r.base + BitVec.ofNat 64 i) = s.mem.read64 (r.base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have hit := caller_region_contains_offset _ (c.poolValid _ l) (i+j.val) (by have := j.isLt;omega)
  exact h.fixed _ (.inr (.inr (.inr ⟨_,l,hit⟩)))

def shiftScope (base : Addr) (s u : CPU) := ShiftVals.RISCV64.scope (shiftBase base) u (args s).n

theorem ShiftEntry.use (p : Addr) (hit : (shiftScope base s u).exclusive p) :
    (scope base s).exclusive p := by
  rcases hit with f | t
  · exact .inl (h.stack_inside c p f)
  · exact .inr (h.state ▸ t)


theorem ShiftEntry.protect (p : Addr) (hit : (shiftScope base s u).protected p) :
    (scope base s).protected p := by
  rcases hit with shared | used
  · rcases shared with code | pool | one | f | n
    · exact .inl (.inr (.inr (.inl code)))
    · exact .inl (.inr (.inr (.inr ⟨_,shift_listed (by simp [shiftRegions]),pool⟩)))
    · exact .inl (.inr (.inr (.inr ⟨_,shift_listed (by simp [shiftRegions]),one⟩)))
    · exact .inl (.inr (.inr (.inr ⟨_,factor_listed _,h.factor_area ▸ f⟩)))
    · exact .inl (.inr (.inr (.inr ⟨_,order_listed,h.order ▸ n⟩)))
  · exact .inr (h.use c p used)

end Crypto.Kzg.CosetFft.RISCV64
