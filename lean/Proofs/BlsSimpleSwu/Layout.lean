import Proofs.BlsFp6Neg.NestedMemory
import Proofs.HMACSHA256.RegionSlice

set_option autoImplicit false
namespace Crypto.BlsSimpleSwu

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)

abbrev Ptr := BitVec 64

/-- The nine 96-byte slots end before the two 8-byte sign results. -/
inductive Operand where
  | input
  | coeff (index : Fin 3)
  | work (index : Fin 9)
  deriving DecidableEq

structure Layout where
  input : Ptr
  table : Ptr
  work : Ptr
  child : Region

def Layout.inputArea (l : Layout) : Region := ⟨l.input, 96⟩
def Layout.tableArea (l : Layout) : Region := ⟨l.table, 288⟩
def Layout.workArea (l : Layout) : Region := ⟨l.work, 880⟩

structure Layout.Valid (l : Layout) : Prop where
  input : l.inputArea.Valid
  table : l.tableArea.Valid
  work : l.workArea.Valid
  workInput : l.workArea.Disjoint l.inputArea
  workTable : l.workArea.Disjoint l.tableArea
  childInput : l.child.Disjoint l.inputArea
  childTable : l.child.Disjoint l.tableArea
  childWork : l.child.Disjoint l.workArea

def Operand.region (l : Layout) : Operand → Region
  | .input => l.inputArea
  | .coeff i => regionSlice l.tableArea (96 * i.val) 96
  | .work i => regionSlice l.workArea (96 * i.val) 96

def Operand.addr (l : Layout) (a : Operand) := (a.region l).base

variable {l : Layout}

theorem Operand.area (l : Layout) (a : Operand) :
    a.region l = BlsFp6Neg.fp2Region (a.addr l) := by cases a <;> rfl

theorem work_bound (i : Fin 9) : 96 * i.val + 96 ≤ l.workArea.bytes := by
  change 96 * i.val + 96 ≤ 880
  omega

theorem table_bound (i : Fin 3) : 96 * i.val + 96 ≤ l.tableArea.bytes := by
  change 96 * i.val + 96 ≤ 288
  omega

theorem Operand.valid (v : l.Valid) (a : Operand) : (a.region l).Valid := by
  cases a with
  | input => exact v.input
  | coeff i => exact regionSlice_valid _ _ _ v.table (table_bound i)
  | work i => exact regionSlice_valid _ _ _ v.work (work_bound i)

theorem work_inside (v : l.Valid) (i : Fin 9) {p : Ptr} (h : ((Operand.work i).region l).Contains p) :
    l.workArea.Contains p :=
  regionSlice_inside _ _ _ v.work (work_bound i) p h

theorem coeff_inside (v : l.Valid) (i : Fin 3) {p : Ptr} (h : ((Operand.coeff i).region l).Contains p) :
    l.tableArea.Contains p :=
  regionSlice_inside _ _ _ v.table (table_bound i) p h

theorem Operand.apart (v : l.Valid) (a : Operand) : l.child.Disjoint (a.region l) := by
  intro p hit
  cases a with
  | input => exact v.childInput p hit
  | coeff i => exact v.childTable p ⟨hit.1, coeff_inside v i hit.2⟩
  | work i => exact v.childWork p ⟨hit.1, work_inside v i hit.2⟩

theorem Operand.distinct (v : l.Valid) {i : Fin 9} {a : Operand} (ne : Operand.work i ≠ a) :
    ((Operand.work i).region l).Disjoint (a.region l) := by
  intro p hit
  cases a with
  | input => exact v.workInput p ⟨work_inside v i hit.1, hit.2⟩
  | coeff j => exact v.workTable p ⟨work_inside v i hit.1, coeff_inside v j hit.2⟩
  | work j =>
    have diff : i.val ≠ j.val := fun eq => ne (congrArg Operand.work (Fin.ext eq))
    rcases lt_or_gt_of_ne diff with lt | gt
    · exact regionSlices_disjoint l.workArea (96*i.val) 96 (96*j.val) 96 v.work (by omega) (work_bound j) p hit
    · exact regionSlices_disjoint l.workArea (96*j.val) 96 (96*i.val) 96 v.work (by omega) (work_bound i) p
        ⟨hit.2,hit.1⟩

def read (l : Layout) (m : Arm64.Memory) (a : Operand) := (BlsFp6Neg.readFp2 m (a.addr l)).values

theorem preserves_read (v : l.Valid) {before after : Arm64.Memory} {a : Operand} {i : Fin 9}
    (ne : Operand.work i ≠ a)
    (keep : ∀ p, ¬l.child.Contains p → ¬((Operand.work i).region l).Contains p → after.cells p = before.cells p) :
    read l after a = read l before a := by
  have valid := Operand.valid v a
  rw [Operand.area] at valid
  apply congrArg BlsFp2Add.Coefficients.values
  apply BlsFp6Neg.fp2_bytes_agree _ _ valid
  intro p hit
  rw [← Operand.area] at hit
  exact keep p (fun h => Operand.apart v a p ⟨h,hit⟩) (fun h => Operand.distinct v ne p ⟨h,hit⟩)

#print axioms Operand.area
#print axioms work_bound
#print axioms table_bound
#print axioms Operand.valid
#print axioms work_inside
#print axioms coeff_inside
#print axioms Operand.apart
#print axioms Operand.distinct
#print axioms preserves_read

end Crypto.BlsSimpleSwu
