import Proofs.BlsG1Affine.CallSites
import Proofs.BlsFp12Conjugate.Fp6Memory
import Proofs.BlsFp12Conjugate.RegionSlice

namespace Crypto.BlsG1Affine

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (Word slice_valid slice_inside slices_disjoint words_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)

structure Layout where
  inputBase : Word
  workBase : Word
  outputBase : Word
  child : Region

def Layout.region (l : Layout) : Buffer → Region
  | .input => ⟨l.inputBase, 144⟩
  | .temporary => ⟨l.workBase, 144⟩
  | .output => ⟨l.outputBase, 96⟩

def Operand.address (l : Layout) (operand : Operand) : Word :=
  (l.region operand.buffer).base + BitVec.ofNat 64 operand.offset

def Operand.area (l : Layout) (operand : Operand) : Region :=
  ⟨operand.address l, 48⟩

structure Layout.Valid (l : Layout) : Prop where
  valid : ∀ buffer, (l.region buffer).Valid
  disjoint : ∀ a b, a ≠ b → (l.region a).Disjoint (l.region b)
  childApart : ∀ buffer, l.child.Disjoint (l.region buffer)

private theorem fits (l : Layout) (op : Operand) :
    op.offset + 48 ≤ (l.region op.buffer).bytes := by
  cases op <;> simp only [Operand.offset, Operand.buffer, Layout.region] <;> omega

theorem Operand.valid {l : Layout} (h : l.Valid) (op : Operand) : (op.area l).Valid :=
  slice_valid (l.region op.buffer) op.offset 48 (h.valid _) (fits l op) (by decide)

theorem Operand.inside {l : Layout} (h : l.Valid) {op : Operand} {p : Word}
    (member : (op.area l).Contains p) : (l.region op.buffer).Contains p :=
  slice_inside (l.region op.buffer) op.offset 48 (h.valid _) (fits l op) (by decide) p member

theorem Operand.outsideChild {l : Layout} (h : l.Valid) {op : Operand} {p : Word}
    (member : (op.area l).Contains p) : ¬ l.child.Contains p :=
  fun clash => h.childApart op.buffer p ⟨clash, op.inside h member⟩

theorem Operand.disjoint {l : Layout} (h : l.Valid) {a b : Operand} (distinct : a ≠ b) :
    (a.area l).Disjoint (b.area l) := by
  by_cases same : a.buffer = b.buffer
  · have order : a.offset + 48 ≤ b.offset ∨ b.offset + 48 ≤ a.offset := by
      cases a <;> cases b <;> simp_all [Operand.buffer, Operand.offset]
      all_goals omega
    rcases order with forward | backward
    · have split := slices_disjoint (l.region a.buffer) a.offset 48 b.offset 48
        (h.valid _) forward (same.symm ▸ fits l b) (by decide) (by decide)
      intro p member
      exact split p ⟨member.1, by simpa only [Operand.area, Operand.address, ← same] using member.2⟩
    · have split := slices_disjoint (l.region b.buffer) b.offset 48 a.offset 48
        (h.valid _) backward (same ▸ fits l a) (by decide) (by decide)
      intro p member
      exact split p ⟨member.2, by simpa only [Operand.area, Operand.address, same] using member.1⟩
  · intro p member
    exact h.disjoint _ _ same p ⟨a.inside h member.1, b.inside h member.2⟩

def read (l : Layout) (m : Arm64.Memory) (op : Operand) : Nat :=
  (readWords m (op.address l)).value

theorem read_kept {l : Layout} (h : l.Valid) {before after : Arm64.Memory} {op out : Operand}
    (distinct : out ≠ op)
    (keeps : ∀ p, ¬ l.child.Contains p → ¬ (out.area l).Contains p → after.cells p = before.cells p) :
    read l after op = read l before op := by
  apply congrArg Crypto.BlsFpNeg.Words.value
  apply words_agree _ _ (op.valid h)
  intro p member
  exact keeps p (op.outsideChild h member) (fun changed => Operand.disjoint h distinct p ⟨changed, member⟩)

end Crypto.BlsG1Affine
