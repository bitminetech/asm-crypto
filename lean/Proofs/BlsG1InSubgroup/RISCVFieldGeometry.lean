import Proofs.BlsG1InSubgroup.RISCVFieldPhase

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG1InSubgroup.Image (riscvBetaDelta)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion savedStack)

set_option maxRecDepth 17000
set_option maxHeartbeats 12000000

def fieldRegion (addr : Addr) : Region := ⟨addr,48⟩

theorem work_field_slice {initial s : CPU} (stack : s.reg 2#5 = initial.reg 2#5 - 448#64)
    (offset : Nat) :
    fieldRegion (s.reg 2#5 + BitVec.ofNat 64 offset) = slice (fullStack initial) (2048 + offset) 48 := by
  unfold fieldRegion slice fullStack
  rw [stack,BitVec.ofNat_add]
  congr 1
  bv_omega

theorem point_field_slice {initial s : CPU} (point : s.reg 9#5 = initial.reg 10#5) (offset : Nat) :
    fieldRegion (s.reg 9#5 + BitVec.ofNat 64 offset) = slice (originalPoint initial) offset 48 := by
  unfold fieldRegion slice originalPoint Crypto.BlsG1Double.pointRegion
  rw [point]

theorem product_stack_slice {initial s : CPU} (stack : s.reg 2#5 = initial.reg 2#5 - 448#64) :
    stackRegion s = slice (fullStack initial) 1968 80 := by
  unfold stackRegion savedStack fullStack slice
  rw [show s.reg 2 = _ from stack]
  congr 1
  bv_omega

theorem field_region_valid {base : Addr} {initial s : CPU} {i : Fin 10}
    (stack : s.reg 2#5 = initial.reg 2#5 - 448#64) (point : s.reg 9#5 = initial.reg 10#5)
    (stackValid : (fullStack initial).Valid) (pointValid : (originalPoint initial).Valid)
    (betaValid : (betaLiteral base).Valid) :
    (fieldRegion ((fieldSite i).left base s)).Valid ∧ (fieldRegion ((fieldSite i).right base s)).Valid ∧
      (fieldRegion ((fieldSite i).output s)).Valid := by
  obtain ⟨lhs,rhs,dst⟩ := field_address_cases i base s
  have validStack {p : Addr} (atStack : fieldStackAddress s p) : (fieldRegion p).Valid := by
    obtain ⟨offset,fit,_,rfl⟩ := atStack
    rw [work_field_slice stack offset]
    exact slice_valid _ _ _ stackValid (by change 2048 + offset + 48 ≤ 2496; omega) (by decide)
  have validInput {p : Addr} (atInput : fieldPointAddress s p) : (fieldRegion p).Valid := by
    obtain ⟨offset,fit,_,rfl⟩ := atInput
    rw [point_field_slice point offset]
    exact slice_valid _ _ _ pointValid fit (by decide)
  refine ⟨lhs.elim validStack validInput, ?_,validStack dst⟩
  rcases rhs with scratch | source | constant
  · exact validStack scratch
  · exact validInput source
  · rw [constant]
    exact betaValid

theorem field_region_aligned {base : Addr} {s : CPU} {i : Fin 10}
    (stack : (s.reg 2#5).toNat % 16 = 0) (point : (s.reg 9#5).toNat % 8 = 0)
    (code : base.toNat % 8 = 0) :
    ((fieldSite i).left base s).toNat % 8 = 0 ∧ ((fieldSite i).right base s).toNat % 8 = 0 ∧
      ((fieldSite i).output s).toNat % 8 = 0 := by
  obtain ⟨lhs,rhs,dst⟩ := field_address_cases i base s
  have offsetAligned (p : Addr) (h : p.toNat % 8 = 0) (offset : Nat) (off : offset % 8 = 0) :
      (p + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have alignedStack {p : Addr} (atStack : fieldStackAddress s p) : p.toNat % 8 = 0 := by
    obtain ⟨offset,_,aligned,rfl⟩ := atStack
    exact offsetAligned _ (by omega) offset aligned
  have alignedPoint {p : Addr} (atPoint : fieldPointAddress s p) : p.toNat % 8 = 0 := by
    obtain ⟨offset,_,aligned,rfl⟩ := atPoint
    exact offsetAligned _ point offset aligned
  refine ⟨lhs.elim alignedStack alignedPoint,?_,alignedStack dst⟩
  rcases rhs with scratch | source | constant
  · exact alignedStack scratch
  · exact alignedPoint source
  · rw [constant]
    change (base + 36960#64).toNat % 8 = 0
    bv_omega

theorem field_output_separates {base : Addr} {initial s : CPU} (i : Fin 10)
    (stack : s.reg 2#5 = initial.reg 2#5 - 448#64) (point : s.reg 9#5 = initial.reg 10#5)
    (stackValid : (fullStack initial).Valid) (pointValid : (originalPoint initial).Valid)
    (pointApart : (fullStack initial).Disjoint (originalPoint initial))
    (betaApart : (fullStack initial).Disjoint (betaLiteral base)) :
    (fieldRegion ((fieldSite i).output s)).Disjoint (fieldRegion ((fieldSite i).left base s)) ∧
    (fieldRegion ((fieldSite i).output s)).Disjoint (fieldRegion ((fieldSite i).right base s)) := by
  have scratch (a b : Nat) (aFit : a + 48 ≤ 336) (bFit : b + 48 ≤ 336)
      (separate : a + 48 ≤ b ∨ b + 48 ≤ a) :
      (fieldRegion (s.reg 2#5 + BitVec.ofNat 64 a)).Disjoint
        (fieldRegion (s.reg 2#5 + BitVec.ofNat 64 b)) := by
    rw [work_field_slice stack a,work_field_slice stack b]
    rcases separate with forward | reverse
    · exact slices_disjoint _ _ _ _ _ stackValid (by omega)
        (by change 2048 + b + 48 ≤ 2496; omega) (by decide) (by decide)
    · intro p collision
      exact slices_disjoint _ _ _ _ _ stackValid (by omega)
        (by change 2048 + a + 48 ≤ 2496; omega) (by decide) (by decide) p ⟨collision.2,collision.1⟩
  have externalPoint (a b : Nat) (aFit : a + 48 ≤ 336) (bFit : b + 48 ≤ 144) :
      (fieldRegion (s.reg 2#5 + BitVec.ofNat 64 a)).Disjoint
        (fieldRegion (s.reg 9#5 + BitVec.ofNat 64 b)) := by
    rw [work_field_slice stack a,point_field_slice point b]
    intro p collision
    exact pointApart p ⟨slice_inside _ _ _ stackValid (by change 2048 + a + 48 ≤ 2496; omega) (by decide) p collision.1,
      slice_inside _ _ _ pointValid bFit (by decide) p collision.2⟩
  have literal (a : Nat) (aFit : a + 48 ≤ 336) :
      (fieldRegion (s.reg 2#5 + BitVec.ofNat 64 a)).Disjoint
        (fieldRegion (base + BitVec.ofInt 64 riscvBetaDelta)) := by
    rw [work_field_slice stack a]
    intro p collision
    exact betaApart p ⟨slice_inside _ _ _ stackValid (by change 2048 + a + 48 ≤ 2496; omega) (by decide) p collision.1,
      collision.2⟩
  fin_cases i
  · exact ⟨scratch 144 96 (by decide) (by decide) (by decide), scratch 144 96 (by decide) (by decide) (by decide)⟩
  · exact ⟨externalPoint 192 96 (by decide) (by decide), externalPoint 192 96 (by decide) (by decide)⟩
  · exact ⟨externalPoint 240 0 (by decide) (by decide), literal 240 (by decide)⟩
  · exact ⟨scratch 288 240 (by decide) (by decide) (by decide), scratch 288 144 (by decide) (by decide) (by decide)⟩
  · exact ⟨scratch 240 0 (by decide) (by decide) (by decide), scratch 240 192 (by decide) (by decide) (by decide)⟩
  · exact ⟨scratch 240 144 (by decide) (by decide) (by decide), scratch 240 96 (by decide) (by decide) (by decide)⟩
  · exact ⟨scratch 144 192 (by decide) (by decide) (by decide), externalPoint 144 96 (by decide) (by decide)⟩
  · exact ⟨externalPoint 192 48 (by decide) (by decide), scratch 192 240 (by decide) (by decide) (by decide)⟩
  · exact ⟨scratch 240 48 (by decide) (by decide) (by decide), scratch 240 144 (by decide) (by decide) (by decide)⟩
  · exact ⟨scratch 144 192 (by decide) (by decide) (by decide), scratch 144 240 (by decide) (by decide) (by decide)⟩

theorem product_stack_separates {base : Addr} {initial s child : CPU} {i : Fin 10}
    (entry : FieldEntry i base s child)
    (stack : s.reg 2#5 = initial.reg 2#5 - 448#64) (point : s.reg 9#5 = initial.reg 10#5)
    (stackValid : (fullStack initial).Valid) (pointValid : (originalPoint initial).Valid)
    (pointApart : (fullStack initial).Disjoint (originalPoint initial))
    (betaApart : (fullStack initial).Disjoint (betaLiteral base)) :
    (stackRegion child).Disjoint (fieldRegion ((fieldSite i).left base s)) ∧
    (stackRegion child).Disjoint (fieldRegion ((fieldSite i).right base s)) ∧
    (stackRegion child).Disjoint (fieldRegion ((fieldSite i).output s)) := by
  have childStack : child.reg 2#5 = initial.reg 2#5 - 448#64 := entry.stack.trans stack
  obtain ⟨left,right,output⟩ := field_address_cases i base s
  have workspace {addr : Addr} (inside : fieldStackAddress s addr) :
      (stackRegion child).Disjoint (fieldRegion addr) := by
    obtain ⟨offset,fits,_,rfl⟩ := inside
    rw [product_stack_slice childStack,work_field_slice stack offset]
    exact slices_disjoint _ _ _ _ _ stackValid (by omega)
      (by change 2048 + offset + 48 ≤ 2496; omega) (by decide) (by decide)
  have source {addr : Addr} (inside : fieldPointAddress s addr) :
      (stackRegion child).Disjoint (fieldRegion addr) := by
    obtain ⟨offset,fits,_,rfl⟩ := inside
    rw [point_field_slice point offset]
    intro addr collision
    exact pointApart addr ⟨product_stack_inside childStack stackValid addr collision.1,
      slice_inside _ _ _ pointValid fits (by decide) addr collision.2⟩
  refine ⟨left.elim workspace source,?_,workspace output⟩
  rcases right with scratch | input | literal
  · exact workspace scratch
  · exact source input
  · rw [literal]
    intro addr collision
    exact betaApart addr ⟨product_stack_inside childStack stackValid addr collision.1,collision.2⟩

theorem field_phase_avoids_saved {initial s child : CPU} {base : Addr} {i : Fin 10}
    (launch : FieldEntry i base s child)
    (stack : s.reg 2#5 = initial.reg 2#5 - 448#64) (valid : (fullStack initial).Valid) :
    (stackRegion child).Disjoint (savedArea initial) ∧
    (fieldRegion (child.reg 12#5)).Disjoint (savedArea initial) := by
  have childStack : child.reg 2#5 = initial.reg 2#5 - 448#64 := launch.stack.trans stack
  have destination : child.reg 12#5 = (fieldSite i).output s := launch.output
  refine ⟨?_,?_⟩
  · rw [product_stack_slice childStack,saved_slice]
    exact slices_disjoint _ _ _ _ _ valid (by decide) (by change 2384 + 112 ≤ 2496; decide) (by decide) (by decide)
  · rw [destination]
    obtain ⟨offset,fits,_,addr⟩ := (field_address_cases i base s).2.2
    rw [addr,work_field_slice stack offset,saved_slice]
    exact slices_disjoint _ _ _ _ _ valid (by omega) (by change 2384 + 112 ≤ 2496; decide) (by decide) (by decide)

#print axioms field_region_valid
#print axioms field_region_aligned
#print axioms field_output_separates
#print axioms product_stack_separates
#print axioms field_phase_avoids_saved

end Crypto.BlsG1InSubgroup.RISCV64
