import Proofs.BlsKeyValidatePoint.RISCVRouting
import Proofs.BlsKeyValidatePoint.RISCVSubgroupPair

set_option maxRecDepth 22000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid slices_disjoint)
open Crypto.BlsG1InSubgroup.RISCV64 (scalarFixed scalarAnchor scalarLiteral betaLiteral
  productAnchor sumBase wrapperRegion originalPoint resultRegion scopeAt scalar_fixed_pc)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)

def subgroupTemplate (s : CPU) : CPU :=
  (((s.put 2#5 (s.reg 2#5 - 272#64)).put 10#5 (pointSlot s).base).put 11#5 (flagSlot s).base)

theorem subgroup_template_stack (s : CPU) : (subgroupTemplate s).reg 2#5 = s.reg 2#5 - 272#64 := by
  simp (config := {decide := true}) [subgroupTemplate, Crypto.RISCV64.reg_put]

theorem subgroup_template_point (s : CPU) : (subgroupTemplate s).reg 10#5 = (pointSlot s).base := by
  simp (config := {decide := true}) [subgroupTemplate, Crypto.RISCV64.reg_put]

theorem subgroup_template_flag (s : CPU) : (subgroupTemplate s).reg 11#5 = (flagSlot s).base := by
  simp (config := {decide := true}) [subgroupTemplate, Crypto.RISCV64.reg_put]

def subgroupStatic (base : Addr) (s : CPU) (p : Addr) : Prop :=
  let b := subgroupBase base
  scalarFixed (scalarAnchor b s) p ∨ (scalarLiteral b).Contains p ∨ (betaLiteral b).Contains p ∨
    (wrapperRegion b).Contains p ∨
    (BlsFpMul.RISCV64.StandardCall.codeRegion (productAnchor b s).pc).Contains p ∨
    (BlsFpMul.RISCV64.StandardCall.constantRegion (productAnchor b s)).Contains p ∨
    (BlsFpAdd.RISCV64.Standard.codeRegion (sumBase b)).Contains p ∨
    (BlsFpAdd.RISCV64.Standard.modulusRegion (sumBase b)).Contains p

theorem subgroup_static_independent (base : Addr) (s t : CPU) (p : Addr) :
    subgroupStatic base s p ↔ subgroupStatic base t p := by
  have eq := scalar_fixed_pc (scalarAnchor (subgroupBase base) s) (scalarAnchor (subgroupBase base) t) rfl p
  simp only [subgroupStatic, eq]
  rfl

theorem subgroup_regions {base : Addr} {initial s t : CPU}
    (sp : s.reg 2#5 = initial.reg 2#5 - 272#64) (entry : SubgroupEntered base initial s t) :
    BlsG1InSubgroup.RISCV64.fullStack t = slice (fullStack initial) 0 2496 ∧
    originalPoint t = pointSlot initial ∧ resultRegion t = flagSlot initial := by
  refine ⟨(stack_slices (entry.stack.trans sp)).1, ?_, ?_⟩
  · rw [originalPoint, entry.point]
    rfl
  · rw [resultRegion, entry.flag]
    rfl

theorem subgroup_shared {base : Addr} {initial s t : CPU} {p : Addr}
    (entry : SubgroupEntered base initial s t) :
    (scopeAt (subgroupBase base) t).shared p ↔ subgroupStatic base initial p ∨ (pointSlot initial).Contains p := by
  have fixed := scalar_fixed_pc (scalarAnchor (subgroupBase base) t) (scalarAnchor (subgroupBase base) initial) rfl p
  have point : originalPoint t = pointSlot initial := by
    rw [originalPoint, entry.point]
    rfl
  simp only [scopeAt, subgroupStatic, point, fixed]
  have prodPc : (productAnchor (subgroupBase base) t).pc = (productAnchor (subgroupBase base) initial).pc := rfl
  have pool : BlsFpMul.RISCV64.StandardCall.constantRegion (productAnchor (subgroupBase base) t) =
      BlsFpMul.RISCV64.StandardCall.constantRegion (productAnchor (subgroupBase base) initial) := rfl
  rw [prodPc, pool]
  apply Iff.of_eq
  ac_rfl

theorem subgroup_protected {base : Addr} {initial s t : CPU} {scope : BorrowScope}
    (h : CallerMemory initial) (sp : s.reg 2#5 = initial.reg 2#5 - 272#64)
    (entry : SubgroupEntered base initial s t)
    (work : ∀ p, (fullStack initial).Contains p → scope.exclusive p)
    (static : ∀ p, subgroupStatic base initial p → scope.shared p) :
    (∀ p, (scopeAt (subgroupBase base) t).protected p → scope.protected p) ∧
    (∀ p, (scopeAt (subgroupBase base) t).exclusive p → scope.exclusive p) := by
  obtain ⟨stk, point, flag⟩ := subgroup_regions sp entry
  have valid := full_stack_valid h
  have fits (p : Addr) (hit : (scopeAt (subgroupBase base) t).exclusive p) : scope.exclusive p := by
    apply work p
    rcases hit with stack | output
    · change (BlsG1InSubgroup.RISCV64.fullStack t).Contains p at stack
      rw [stk] at stack
      exact slice_inside _ 0 2496 valid (by change 2496 ≤ 2768; decide) (by decide) p stack
    · change (resultRegion t).Contains p at output
      rw [flag] at output
      exact slice_inside _ 2640 8 valid (by change 2648 ≤ 2768; decide) (by decide) p output
  refine ⟨?_, fits⟩
  intro p hit
  rcases hit with shared | exclusive
  · rcases (subgroup_shared entry).mp shared with fixed | atPoint
    · exact .inl (static p fixed)
    · exact .inr (work p (slice_inside _ 2496 144 valid (by change 2640 ≤ 2768; decide) (by decide) p atPoint))
  · exact .inr (fits p exclusive)

end Crypto.BlsKeyValidatePoint.RISCV64
