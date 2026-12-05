import Proofs.BlsFp12Mul.Plan
import Proofs.BlsFp12Conjugate.RegionSlice
import Proofs.BlsFp12Conjugate.Fp6Memory

namespace Crypto.BlsFp12Mul

open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp6 gatherFp6 coefficientRegion fp2_bytes_agree
  fp2_boundary coefficient_in_full)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp6Mul (toFp6 fromFp6)
open Crypto.X25519.Add (Word)
open EthLib.Cryptography.Bls (Fp6 Fp12)

structure Layout where
  result : Word
  left : Word
  right : Word
  work : Word
  child : Region

def whole (base : Word) : Region := ⟨base, 576⟩
def workArea (l : Layout) : Region := ⟨l.work, 1152⟩
def coefficientAt (base : Word) (i : Fin 2) : Word := base + BitVec.ofNat 64 (288 * i.val)
def workAt (l : Layout) (i : Fin 4) : Word := l.work + BitVec.ofNat 64 (288 * i.val)

def Operand.address (l : Layout) : Operand → Word
  | .left i => coefficientAt l.left i
  | .right i => coefficientAt l.right i
  | .scratch i => workAt l i

def Output.address (l : Layout) : Output → Word
  | .scratch i => workAt l i
  | .low => l.result

structure Layout.Valid (l : Layout) : Prop where
  result : (whole l.result).Valid
  left : (whole l.left).Valid
  right : (whole l.right).Valid
  work : (workArea l).Valid
  workLeft : (workArea l).Disjoint (whole l.left)
  workRight : (workArea l).Disjoint (whole l.right)
  workOut : (workArea l).Disjoint (whole l.result)
  childWork : l.child.Disjoint (workArea l)
  childLeft : l.child.Disjoint (whole l.left)
  childRight : l.child.Disjoint (whole l.right)
  childOut : l.child.Disjoint (whole l.result)

theorem coefficient_valid {base : Word} (h : (whole base).Valid) (i : Fin 2) :
    (fullRegion (coefficientAt base i)).Valid :=
  slice_valid _ _ _ h (by change 288 * i.val + 288 ≤ 576; omega) (by decide)

theorem coefficient_inside {base : Word} (h : (whole base).Valid) (i : Fin 2) (p : Word) :
    (fullRegion (coefficientAt base i)).Contains p → (whole base).Contains p :=
  slice_inside _ _ _ h (by change 288 * i.val + 288 ≤ 576; omega) (by decide) p

theorem work_valid {l : Layout} (v : l.Valid) (i : Fin 4) : (fullRegion (workAt l i)).Valid :=
  slice_valid _ _ _ v.work (by change 288 * i.val + 288 ≤ 1152; omega) (by decide)

theorem work_inside {l : Layout} (v : l.Valid) (i : Fin 4) (p : Word) :
    (fullRegion (workAt l i)).Contains p → (workArea l).Contains p :=
  slice_inside _ _ _ v.work (by change 288 * i.val + 288 ≤ 1152; omega) (by decide) p

theorem work_disjoint {l : Layout} (v : l.Valid) (i j : Fin 4) (apart : i ≠ j) :
    (fullRegion (workAt l i)).Disjoint (fullRegion (workAt l j)) := by
  have iFit : 288 * i.val + 288 ≤ (workArea l).bytes := by change _ ≤ 1152; omega
  have jFit : 288 * j.val + 288 ≤ (workArea l).bytes := by change _ ≤ 1152; omega
  have different : i.val ≠ j.val := fun h => apart (Fin.ext h)
  rcases lt_or_gt_of_ne different with ij | ji
  · exact slices_disjoint _ _ _ _ _ v.work (by omega) jFit (by decide) (by decide)
  · intro p both
    exact slices_disjoint _ _ _ _ _ v.work (by omega) iFit (by decide) (by decide) p both.symm

theorem operand_valid {l : Layout} (v : l.Valid) (a : Operand) :
    (fullRegion (a.address l)).Valid := by
  cases a with
  | left i => exact coefficient_valid v.left i
  | right i => exact coefficient_valid v.right i
  | scratch i => exact work_valid v i

theorem fp6_bytes_agree (m n : Arm64.Memory) {base : Word} (valid : (fullRegion base).Valid)
    (same : ∀ p, (fullRegion base).Contains p → m.cells p = n.cells p) :
    readFp6 m base = readFp6 n base := by
  apply congrArg gatherFp6
  funext lane
  apply fp2_bytes_agree _ _ (fp2_boundary valid lane)
  exact fun p hit => same p (coefficient_in_full valid lane hit)

def element (m : Arm64.Memory) (p : Word) : BlsFp12Conjugate.Element :=
  ⟨(readFp6 m p).bytes, (readFp6 m (p + 288#64)).bytes⟩

def values (m : Arm64.Memory) (p : Word) : BlsFp12Conjugate.Value :=
  ((readFp6 m p).values, (readFp6 m (p + 288#64)).values)

def isCanonical (m : Arm64.Memory) (p : Word) : Prop :=
  ∀ i : Fin 2, (readFp6 m (coefficientAt p i)).canonical

def read (l : Layout) (m : Arm64.Memory) (a : Operand) : Fp6 :=
  toFp6 (readFp6 m (a.address l)).bytes

theorem read_congr {l : Layout} {m n : Arm64.Memory} (v : l.Valid) (a : Operand)
    (same : ∀ p, (fullRegion (a.address l)).Contains p → m.cells p = n.cells p) :
    read l m a = read l n a :=
  congrArg (toFp6 ∘ Coefficients.bytes) (fp6_bytes_agree m n (operand_valid v a) same)

structure Step (l : Layout) (site : Site) (m n : Arm64.Memory) : Prop where
  value : (readFp6 n (site.output.address l)).values =
    fromFp6 (site.operation.evaluate (read l m))
  frame : ∀ p, ¬ l.child.Contains p → ¬ (fullRegion (site.output.address l)).Contains p →
    n.cells p = m.cells p

inductive Flow (l : Layout) : List Site → Arm64.Memory → Arm64.Memory → Prop where
  | nil (m) : Flow l [] m m
  | step {site tail m n out} (localStep : Step l site m n) (more : Flow l tail n out) :
      Flow l (site :: tail) m out

end Crypto.BlsFp12Mul
