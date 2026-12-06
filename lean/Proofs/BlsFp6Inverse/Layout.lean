import Proofs.BlsFp6Inverse.CallSites
import Proofs.BlsFp6MulV.Memory

namespace Crypto.BlsFp6Inverse

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (Word slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp6Neg (fp2Region)

structure Layout where
  inputBase : Word
  workBase : Word
  resultBase : Word
  child : Region

def Layout.group (l : Layout) : SlotGroup → Region
  | .input => ⟨l.inputBase, 288⟩
  | .work => ⟨l.workBase, 480⟩
  | .result => ⟨l.resultBase, 288⟩

def Operand.address (l : Layout) (op : Operand) : Word :=
  (l.group op.group).base + BitVec.ofNat 64 op.offset

def Operand.region (l : Layout) (op : Operand) : Region :=
  fp2Region (op.address l)

structure Layout.Valid (l : Layout) : Prop where
  valid : ∀ g, (l.group g).Valid
  separated : ∀ g h, g ≠ h → (l.group g).Disjoint (l.group h)
  childApart : ∀ g, l.child.Disjoint (l.group g)

private theorem offset_fits (l : Layout) (op : Operand) :
    op.offset + 96 ≤ (l.group op.group).bytes := by
  rcases op with i | i
  · change 96 * i.val + 96 ≤ 288
    have := i.isLt
    omega
  · fin_cases i <;> simp [Operand.offset, Operand.group, Layout.group]

theorem Operand.valid {l : Layout} (h : l.Valid) (op : Operand) : (op.region l).Valid :=
  slice_valid (l.group op.group) op.offset 96 (h.valid _) (offset_fits _ _) (by decide)

theorem Operand.inside {l : Layout} (h : l.Valid) (op : Operand) {p : Word}
    (member : (op.region l).Contains p) : (l.group op.group).Contains p :=
  slice_inside (l.group op.group) op.offset 96 (h.valid _) (offset_fits _ _) (by decide) p member

theorem Operand.disjoint {l : Layout} (h : l.Valid) {a b : Operand} (distinct : a ≠ b) :
    (a.region l).Disjoint (b.region l) := by
  by_cases group : a.group = b.group
  · have separate : a.offset + 96 ≤ b.offset ∨ b.offset + 96 ≤ a.offset := by
      rcases a with a | a <;> rcases b with b | b
      all_goals fin_cases a <;> fin_cases b <;> simp [Operand.group, Operand.offset] at distinct group ⊢
    rcases separate with forward | backward
    · have result := slices_disjoint (l.group a.group) a.offset 96 b.offset 96
        (h.valid _) forward (group.symm ▸ offset_fits l b) (by decide) (by decide)
      intro p hit
      apply result p
      exact ⟨hit.1, by simpa only [region, address, ← group] using hit.2⟩
    · have result := slices_disjoint (l.group b.group) b.offset 96 a.offset 96
        (h.valid _) backward (group ▸ offset_fits l a) (by decide) (by decide)
      intro p hit
      apply result p
      exact ⟨hit.2, by simpa only [region, address, group] using hit.1⟩
  · intro p both
    exact h.separated _ _ group p ⟨a.inside h both.1, b.inside h both.2⟩

theorem Operand.outsideChild {l : Layout} (h : l.Valid) (op : Operand) {p : Word}
    (member : (op.region l).Contains p) : ¬ l.child.Contains p :=
  fun clash => h.childApart op.group p ⟨clash, op.inside h member⟩

def read (l : Layout) (m : Arm64.Memory) (op : Operand) : Crypto.BlsFp6Mul.Pair :=
  (Crypto.BlsFp6Neg.readFp2 m (op.address l)).values

theorem preserves_read {l : Layout} (h : l.Valid) {before after : Arm64.Memory} {op out : Operand}
    (distinct : out ≠ op)
    (keeps : ∀ p, ¬ l.child.Contains p → ¬ (out.region l).Contains p → after.cells p = before.cells p) :
    read l after op = read l before op := by
  apply congrArg Crypto.BlsFp2Add.Coefficients.values
  apply Crypto.BlsFp6Neg.fp2_bytes_agree _ _ (op.valid h)
  intro p member
  exact keeps p (op.outsideChild h member) (fun changed => Operand.disjoint h distinct p ⟨changed, member⟩)

end Crypto.BlsFp6Inverse
