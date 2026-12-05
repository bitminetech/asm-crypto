import Proofs.BlsFp12Square.Plan
import Proofs.BlsFp12Mul.Memory

namespace Crypto.BlsFp12Square

open Crypto.Baseline (Region)
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_valid coefficient_inside element values
  isCanonical fp6_bytes_agree)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp6)
open Crypto.BlsFp6Mul (toFp6 fromFp6)
open Crypto.X25519.Add (Word)
open EthLib.Cryptography.Bls (Fp6)

structure Layout where
  result : Word
  input : Word
  scratch : Word
  child : Region

def workArea (l : Layout) : Region := ⟨l.scratch, 864⟩
def workAt (l : Layout) (i : Fin 3) : Word := l.scratch + BitVec.ofNat 64 (288 * i.val)

def Operand.address (l : Layout) : Operand → Word
  | .input i => coefficientAt l.input i
  | .scratch i => workAt l i

def Destination.address (l : Layout) : Destination → Word
  | .scratch i => workAt l i
  | .result i => coefficientAt l.result i

structure Layout.Valid (l : Layout) : Prop where
  result : (whole l.result).Valid
  input : (whole l.input).Valid
  work : (workArea l).Valid
  workInput : (workArea l).Disjoint (whole l.input)
  workOut : (workArea l).Disjoint (whole l.result)
  childWork : l.child.Disjoint (workArea l)
  childInput : l.child.Disjoint (whole l.input)
  childOut : l.child.Disjoint (whole l.result)

theorem work_valid {l : Layout} (v : l.Valid) (i : Fin 3) : (fullRegion (workAt l i)).Valid :=
  slice_valid _ _ _ v.work (by change 288 * i.val + 288 ≤ 864; omega) (by decide)

theorem work_inside {l : Layout} (v : l.Valid) (i : Fin 3) (p : Word) :
    (fullRegion (workAt l i)).Contains p → (workArea l).Contains p :=
  slice_inside _ _ _ v.work (by change 288 * i.val + 288 ≤ 864; omega) (by decide) p

private theorem slots_disjoint {base : Word} {size n : Nat} (fit : (⟨base, size⟩ : Region).Valid)
    (i j : Fin n) (apart : i ≠ j) (within : 288 * n ≤ size) :
    (fullRegion (base + BitVec.ofNat 64 (288 * i.val))).Disjoint
      (fullRegion (base + BitVec.ofNat 64 (288 * j.val))) := by
  have iFit : 288 * i.val + 288 ≤ size := by omega
  have jFit : 288 * j.val + 288 ≤ size := by omega
  have different : i.val ≠ j.val := fun h => apart (Fin.ext h)
  rcases lt_or_gt_of_ne different with ij | ji
  · exact slices_disjoint _ _ _ _ _ fit (by omega) jFit (by decide) (by decide)
  · intro p both
    exact slices_disjoint _ _ _ _ _ fit (by omega) iFit (by decide) (by decide) p both.symm

theorem work_disjoint {l : Layout} (v : l.Valid) (i j : Fin 3) (apart : i ≠ j) :
    (fullRegion (workAt l i)).Disjoint (fullRegion (workAt l j)) :=
  slots_disjoint v.work i j apart (by decide)

theorem coefficients_disjoint {base : Word} (fit : (whole base).Valid) (i j : Fin 2) (apart : i ≠ j) :
    (fullRegion (coefficientAt base i)).Disjoint (fullRegion (coefficientAt base j)) :=
  slots_disjoint fit i j apart (by decide)

theorem operand_valid {l : Layout} (v : l.Valid) (a : Operand) :
    (fullRegion (a.address l)).Valid := by
  cases a with
  | input i => exact coefficient_valid v.input i
  | scratch i => exact work_valid v i

theorem destination_valid {l : Layout} (v : l.Valid) (out : Destination) :
    (fullRegion (out.address l)).Valid := by
  cases out with
  | result i => exact coefficient_valid v.result i
  | scratch i => exact work_valid v i

def read (l : Layout) (m : Arm64.Memory) (a : Operand) : Fp6 :=
  toFp6 (readFp6 m (a.address l)).bytes

structure Step (l : Layout) (site : Site) (m n : Arm64.Memory) : Prop where
  value : (readFp6 n (site.destination.address l)).values =
    fromFp6 (site.operation.evaluate (read l m))
  frame : ∀ p, ¬ l.child.Contains p → ¬ (fullRegion (site.destination.address l)).Contains p →
    n.cells p = m.cells p

inductive Flow (l : Layout) : List Site → Arm64.Memory → Arm64.Memory → Prop where
  | nil (m) : Flow l [] m m
  | step {site tail m n out} (localStep : Step l site m n) (more : Flow l tail n out) :
      Flow l (site :: tail) m out

end Crypto.BlsFp12Square
