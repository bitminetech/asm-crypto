import Proofs.KzgInterpolate.ARMPrefix
import Proofs.KzgInterpolate.Semantics
import Proofs.KzgCosetFft.ARMNested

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

structure ShiftEntry (base : Word) (s u : State) : Prop where
  pc : u.pc = shiftBase base
  stack : u.sp = localStack s
  vals : u.readReg64 .x0 = (args base s).vals
  count : u.readReg64 .x1 = (args base s).count
  source : u.readReg64 .x2 = (inverseSlot s).base
  inputs : ScaledInput (poly s) (table s) (shiftInput s) (inverseSlot s) s.mem u.mem
  size : u.mem.read64 (args base s).length.base = 64#64
  alignment : (inverseSlot s).base.toNat % 8 = 0
  link : u.readReg64 .lr = base + 116#64
  live : u.status = .Running
  fixed : ∀ r ∈ suffixRegions base, ∀ p, r.Contains p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  perm : ∀ p, (scope base s).protected p → u.mem.perm p = s.mem.perm p

variable {base : Word} {s u : State} (c : Invocation base s) (h : ShiftEntry base s u)

theorem shift_listed {r : Region} (hr : r ∈ suffixRegions base) : r ∈ fixedRegions base s := by
  simp only [fixedRegions,List.mem_cons,List.mem_append]
  simp [hr]

theorem shift_code_listed {r : Region} (l : r ∈ ShiftVals.ARM64.fixedRegions (shiftBase base)) : r ∈ fixedRegions base s :=
  shift_listed (by simp [suffixRegions,l])

theorem factor_listed : inverseSlot s ∈ fixedRegions base s := by
  simp [fixedRegions]

include h
theorem ShiftEntry.factor_area : factorArea u = inverseSlot s := by
  unfold factorArea
  rw [h.source]
  rfl

theorem ShiftEntry.order : countArea u = (args base s).length := by
  unfold countArea
  rw [h.count]
  rfl

theorem ShiftEntry.state : valuesArea (u.readReg64 .x0) (args base s).n = poly s := by
  rw [h.vals]
  rfl

theorem ShiftEntry.stack_part : ShiftVals.ARM64.frameArea u = regionSlice (frame s) 208 160 := by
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
  exact regionSlice_inside _ _ _ c.frame_valid (by change 208 + 160 ≤ 464;decide) p hit

theorem ShiftEntry.stack_away (p : Word) (hit : (savedArea s).Contains p) :
    ¬ (ShiftVals.ARM64.frameArea u).Contains p := by
  rw [h.stack_part]
  exact fun q => regionSlices_disjoint (frame s) 208 160 368 96 c.frame_valid
    (by decide) (by change 368 + 96 ≤ 464;decide) p ⟨q,hit⟩

theorem ShiftEntry.block {r : Region} (l : r ∈ suffixRegions base) (width : 32 ≤ r.bytes) :
    readLimbs u.mem r.base = readLimbs s.mem r.base := by
  apply block_read_same _ (c.fixedValid _ (shift_listed l)) width
  intro p hit
  exact h.fixed _ l p hit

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
  have hit := caller_region_contains_offset _ (c.fixedValid _ (shift_listed l)) (i+j.val) (by have := j.isLt;omega)
  exact h.fixed _ l _ hit

def shiftScope (base : Word) (s u : State) := ShiftVals.ARM64.scope (shiftBase base) u (args base s).n

theorem ShiftEntry.use (p : Word) (hit : (shiftScope base s u).exclusive p) :
    (scope base s).exclusive p := by
  rcases hit with f | t
  · exact .inl (h.stack_inside c p f)
  · exact .inr (.inr (h.state ▸ t))


theorem ShiftEntry.protect (p : Word) (hit : (shiftScope base s u).protected p) :
    (scope base s).protected p := by
  rcases hit with shared | used
  · rcases shared with (f | n) | ⟨r,l,y⟩
    · exact .inl ⟨_,factor_listed,h.factor_area ▸ f⟩
    · exact .inl ⟨_,order_listed,by rw [h.order] at n; exact n⟩
    · exact .inl ⟨_,shift_code_listed l,y⟩
  · exact .inr (h.use c p used)

end Crypto.Kzg.Interpolate.ARM64
