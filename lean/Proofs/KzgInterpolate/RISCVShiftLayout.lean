import Proofs.KzgInterpolate.RISCVPrefixPair
import Proofs.KzgInterpolate.Semantics
import Proofs.KzgCosetFft.RISCVNested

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

structure ShiftEntry (base : Addr) (s u : CPU) : Prop where
  pc : u.pc = shiftBase base
  stack : u.reg 2#5 = s.reg 2#5 - 112#64
  vals : u.reg 10#5 = (args base s).vals
  count : u.reg 11#5 = (args base s).count
  source : u.reg 12#5 = (inverseSlot s).base
  inputs : ScaledInput (poly s) (table s) (shiftInput s) (inverseSlot s) s.mem u.mem
  size : u.mem.read64 (args base s).length.base = 64#64
  alignment : (inverseSlot s).base.toNat % 8 = 0
  link : u.reg 1#5 = base + 130#64
  fixed : ∀ r ∈ suffixRegions base, ∀ p, r.Contains p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  write : ∀ p, (scope base s).protected p → s.mem.canWrite p 1 = true → u.mem.canWrite p 1 = true

variable {base : Addr} {s u : CPU} (c : Invocation base s) (h : ShiftEntry base s u)

theorem shift_listed {r : Region} (hr : r ∈ suffixRegions base) : r ∈ constants base s := by
  simp only [constants,List.mem_cons,List.mem_append]
  simp [hr]

theorem factor_listed : inverseSlot s ∈ constants base s := by
  simp [constants]

theorem shift_region (i : ShiftVals.RISCV64.Image) :
    ShiftVals.RISCV64.imageArea (shiftBase base) i ∈ suffixRegions base := by
  cases i <;> simp [suffixRegions]

theorem shift_code_fixed {p : Addr} (hit : ∃ i, (ShiftVals.RISCV64.imageArea (shiftBase base) i).Contains p) :
    fixedRegion base s p := by
  obtain ⟨i,l⟩ := hit
  exact .inr (.inr (.inr ⟨_,shift_listed (shift_region i),l⟩))

include h
theorem ShiftEntry.factor_area : factorArea u = inverseSlot s := by
  unfold factorArea
  rw [h.source]
  rfl

theorem ShiftEntry.order : countArea u = (args base s).length := by
  unfold countArea
  rw [h.count]
  rfl

theorem ShiftEntry.state : valuesArea (u.reg 10#5) (args base s).n = poly s := by
  rw [h.vals]
  rfl

theorem ShiftEntry.stack_part : ShiftVals.RISCV64.stackArea u = regionSlice (frame s) 224 256 := by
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
  exact regionSlice_inside _ _ _ c.frame_valid (by change 224 + 256 ≤ 592;decide) p hit

theorem ShiftEntry.stack_away (p : Addr) (hit : (saves s).Contains p) :
    ¬ (ShiftVals.RISCV64.stackArea u).Contains p := by
  rw [h.stack_part]
  exact fun q => regionSlices_disjoint (frame s) 224 256 480 112 c.frame_valid
    (by decide) (by change 480 + 112 ≤ 592;decide) p ⟨q,hit⟩

theorem ShiftEntry.block {r : Region} (l : r ∈ suffixRegions base) (width : 32 ≤ r.bytes) :
    readLimbs u.mem r.base = readLimbs s.mem r.base := by
  apply block_read_same _ (c.poolValid _ (shift_listed l)) width
  intro p hit
  exact h.fixed _ l _ hit

theorem ShiftEntry.factor_value :
    (readLimbs u.mem (factorArea u).base).value =
      inverseShift (Crypto.Kzg.BatchInverse.residue s.mem (shiftInput s).base) := by
  rw [h.factor_area]
  exact h.inputs.factor

theorem ShiftEntry.word {r : Region} (l : r ∈ suffixRegions base) (i : Nat) (width : i + 8 ≤ r.bytes) :
    u.mem.read64 (r.base + BitVec.ofNat 64 i) = s.mem.read64 (r.base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have hit := caller_region_contains_offset _ (c.poolValid _ (shift_listed l)) (i+j.val) (by have := j.isLt;omega)
  exact h.fixed _ l _ hit

def shiftScope (base : Addr) (s u : CPU) := ShiftVals.RISCV64.scope (shiftBase base) u (args base s).n

theorem ShiftEntry.use (p : Addr) (hit : (shiftScope base s u).exclusive p) :
    (scope base s).exclusive p := by
  rcases hit with f | t
  · exact .inl (h.stack_inside c p f)
  · exact .inr (.inr (h.state ▸ t))


theorem ShiftEntry.protect (p : Addr) (hit : (shiftScope base s u).protected p) :
    (scope base s).protected p := by
  rcases hit with shared | used
  · rcases shared with code | pool | one | f | n
    · exact .inl (shift_code_fixed code)
    · exact .inl (.inr (.inr (.inr ⟨_,shift_listed (by simp [suffixRegions]),pool⟩)))
    · exact .inl (.inr (.inr (.inr ⟨_,shift_listed (by simp [suffixRegions]),one⟩)))
    · exact .inl (.inr (.inr (.inr ⟨_,factor_listed,h.factor_area ▸ f⟩)))
    · exact .inl (.inr (.inr (.inr ⟨_,order_listed,by rw [h.order] at n; exact n⟩)))
  · exact .inr (h.use c p used)

end Crypto.Kzg.Interpolate.RISCV64
