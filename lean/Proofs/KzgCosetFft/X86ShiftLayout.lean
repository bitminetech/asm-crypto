import Proofs.KzgCosetFft.X86Transform
import Proofs.KzgCosetFft.Semantics

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.X86_64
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

structure ShiftEntry (profile : Profile) (base : Val) (s u : Cpu) : Prop where
  pc : u.rip = shiftBase base
  stack : u.regs.get .rsp = childStack s
  vals : u.regs.get .rdi = (args s).vals
  count : u.regs.get .rsi = (args s).count
  source : u.regs.get .rdx = (factorRegion base (backward s)).base
  inputs : (args s).Inputs (byteView u.mem)
  live : u.ms = none
  link : u.mem.readSize .q (u.regs.get .rsp) = base + (if backward s then 88#64 else 46#64)
  fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p

variable {profile : Profile} {base : Val} {s u : Cpu} (c : Invocation profile base s) (h : ShiftEntry profile base s u)

theorem shift_listed {r : Region} (hr : r ∈ shiftRegions base) : r ∈ fixedRegions profile base s := by
  simp [fixedRegions,hr]

theorem factor_listed (i : Bool) : factorRegion base i ∈ fixedRegions profile base s := by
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

theorem ShiftEntry.state : valuesArea (u.regs.get .rdi) (args s).n = poly s := by
  rw [h.vals]
  rfl

theorem ShiftEntry.stack_part : ShiftVals.X86_64.stackArea u = regionSlice (frame s) 40 168 := by
  unfold ShiftVals.X86_64.stackArea frame
  rw [h.stack,stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.regs.get .rsp - 64#64 - 168#64,168⟩ : Region) =
    ⟨s.regs.get .rsp - 232#64,168⟩
  rw [BitVec.sub_sub]
  rfl

include c
theorem ShiftEntry.stack_inside (p : Val) (hit : (ShiftVals.X86_64.stackArea u).Contains p) :
    (frame s).Contains p := by
  rw [h.stack_part] at hit
  exact regionSlice_inside _ _ _ c.frame_valid (by change 40 + 168 ≤ 272;decide) p hit

theorem ShiftEntry.stack_away (p : Val) (hit : (outerSaves s).Contains p) :
    ¬ (ShiftVals.X86_64.stackArea u).Contains p := by
  rw [h.stack_part]
  exact fun q => regionSlices_disjoint (frame s) 40 168 224 48 c.frame_valid
    (by decide) (by change 224 + 48 ≤ 272;decide) p ⟨q,hit⟩

theorem ShiftEntry.block {r : Region} (l : r ∈ fixedRegions profile base s) (width : 32 ≤ r.bytes) :
    readLimbs (byteView u.mem) r.base = readLimbs (byteView s.mem) r.base := by
  apply block_read_same _ (c.fixedValid _ l) width
  intro p hit
  exact Crypto.Kzg.FrPow.X86_64.same_cell_of_read (h.fixed _ l p hit)

theorem ShiftEntry.factor_value :
    (readLimbs (byteView u.mem) (factorArea u).base).value = factor (backward s) := by
  rw [h.factor_area,h.block c (factor_listed _) (by change 32 ≤ 32;decide)]
  exact c.factors _

theorem ShiftEntry.word {r : Region} (l : r ∈ fixedRegions profile base s) (i : Nat) (width : i + 8 ≤ r.bytes) :
    (byteView u.mem).read64 (r.base + BitVec.ofNat 64 i) = (byteView s.mem).read64 (r.base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have hit := caller_region_contains_offset _ (c.fixedValid _ l) (i+j.val) (by have := j.isLt;omega)
  exact Crypto.Kzg.FrPow.X86_64.same_cell_of_read (h.fixed _ l _ hit)

def shiftScope (profile : Profile) (base : Val) (s u : Cpu) := ShiftVals.X86_64.scope (shiftBase base) u (args s).n

theorem ShiftEntry.use (p : Val) (hit : (shiftScope profile base s u).exclusive p) :
    (scope profile base s).exclusive p := by
  rcases hit with f | t
  · exact .inl (h.stack_inside c p f)
  · exact .inr (h.state ▸ t)


theorem ShiftEntry.link_area : ShiftVals.X86_64.linkArea u = childLink s := by
  unfold ShiftVals.X86_64.linkArea
  rw [h.stack,← child_link_base]
  rfl

theorem ShiftEntry.fixed_list {r : Region} (hr : r ∈ ShiftVals.X86_64.fixedRegions (shiftBase base) u) :
    r = childLink s ∨ r ∈ fixedRegions profile base s := by
  simp only [ShiftVals.X86_64.fixedRegions,h.link_area c,h.factor_area,h.order,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with e | e | e | e | e | e | e
  · exact .inl e
  · exact .inr (e.symm ▸ factor_listed _)
  · exact .inr (e.symm ▸ shift_listed (by simp [shiftRegions]))
  · exact .inr (e.symm ▸ shift_listed (by simp [shiftRegions]))
  · exact .inr (e.symm ▸ shift_listed (by simp [shiftRegions]))
  · exact .inr (e.symm ▸ shift_listed (by simp [shiftRegions]))
  · exact .inr (e.symm ▸ order_listed)

theorem ShiftEntry.protect (p : Val) (hit : (shiftScope profile base s u).protected p) :
    (scope profile base s).protected p := by
  rcases hit with shared | used
  · obtain ⟨r,l,y⟩ := shared
    rcases h.fixed_list c l with rfl' | listed
    · exact .inr (.inl (c.link_in_frame p (rfl' ▸ y)))
    · exact .inl ⟨_,listed,y⟩
  · exact .inr (h.use c p used)

end Crypto.Kzg.CosetFft.X86_64
