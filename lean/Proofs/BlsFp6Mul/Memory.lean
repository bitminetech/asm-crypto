import Proofs.BlsFp6Mul.Plan
import Proofs.BlsFp6MulV.Memory

namespace Crypto.BlsFp6Mul

open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (readFp2 readFp6 fullRegion fp2Region fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (Word slice slice_valid slice_inside slices_disjoint copyWords copied_word)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)

structure Layout where
  result : Word
  left : Word
  right : Word
  work : Word
  child : Region

def workRegion (l : Layout) : Region := ⟨l.work, 768⟩

def workAddress (l : Layout) (i : Fin 8) : Word := l.work + BitVec.ofNat 64 (96 * i.val)

def inputAddress (a : Word) (i : Fin 3) : Word := a + BitVec.ofNat 64 (96 * i.val)

def Operand.resolve (l : Layout) : Operand → Word
  | .left i => inputAddress l.left i
  | .right i => inputAddress l.right i
  | .scratch i => workAddress l i

structure Layout.Valid (l : Layout) : Prop where
  result : (fullRegion l.result).Valid
  left : (fullRegion l.left).Valid
  right : (fullRegion l.right).Valid
  work : (workRegion l).Valid
  workLeft : (workRegion l).Disjoint (fullRegion l.left)
  workRight : (workRegion l).Disjoint (fullRegion l.right)
  workResult : (workRegion l).Disjoint (fullRegion l.result)
  childWork : l.child.Disjoint (workRegion l)
  childLeft : l.child.Disjoint (fullRegion l.left)
  childRight : l.child.Disjoint (fullRegion l.right)

theorem operand_valid {l : Layout} (v : l.Valid) (a : Operand) : (fp2Region (a.resolve l)).Valid := by
  cases a with
  | left i =>
    exact slice_valid (fullRegion l.left) (96 * i.val) 96 v.left
      (by change _ ≤ 288; have := i.isLt; omega) (by decide)
  | right i =>
    exact slice_valid (fullRegion l.right) (96 * i.val) 96 v.right
      (by change _ ≤ 288; have := i.isLt; omega) (by decide)
  | scratch i =>
    exact slice_valid (workRegion l) (96 * i.val) 96 v.work
      (by change _ ≤ 768; have := i.isLt; omega) (by decide)

theorem operand_inside {l : Layout} (v : l.Valid) (a : Operand) (p : Word) :
    (fp2Region (a.resolve l)).Contains p →
      (match a with
       | .left _ => fullRegion l.left
       | .right _ => fullRegion l.right
       | .scratch _ => workRegion l).Contains p := by
  cases a with
  | left i =>
    exact slice_inside (fullRegion l.left) (96 * i.val) 96 v.left
      (by change _ ≤ 288; have := i.isLt; omega) (by decide) p
  | right i =>
    exact slice_inside (fullRegion l.right) (96 * i.val) 96 v.right
      (by change _ ≤ 288; have := i.isLt; omega) (by decide) p
  | scratch i =>
    exact slice_inside (workRegion l) (96 * i.val) 96 v.work
      (by change _ ≤ 768; have := i.isLt; omega) (by decide) p

theorem work_disjoint {l : Layout} (v : l.Valid) (i j : Fin 8) (different : i ≠ j) :
    (fp2Region (workAddress l i)).Disjoint (fp2Region (workAddress l j)) := by
  have distinct : i.val ≠ j.val := fun h => different (Fin.ext h)
  have inside (a : Fin 8) : 96 * a.val + 96 ≤ (workRegion l).bytes := by
    change _ ≤ 768
    have := a.isLt
    omega
  by_cases order : i.val < j.val
  · exact slices_disjoint (workRegion l) (96 * i.val) 96 (96 * j.val) 96 v.work
      (by omega) (inside j) (by decide) (by decide)
  · intro p both
    exact slices_disjoint (workRegion l) (96 * j.val) 96 (96 * i.val) 96 v.work
      (by omega) (inside i) (by decide) (by decide) p both.symm

def read (l : Layout) (m : Arm64.Memory) (a : Operand) : Pair :=
  (readFp2 m (a.resolve l)).values

def Operation.concrete (l : Layout) (m : Arm64.Memory) : Operation → Pair
  | .multiply a b => product (read l m a) (read l m b)
  | .add a b => Crypto.BlsFp6Mul.add (read l m a) (read l m b)
  | .subtract a b => Crypto.BlsFp6Mul.subtract (read l m a) (read l m b)
  | .nonresidue a => Crypto.BlsFp6Mul.nonresidue (read l m a)

structure Step (l : Layout) (site : Site) (before after : Arm64.Memory) : Prop where
  value : read l after (.scratch site.output) = site.operation.concrete l before
  cells : ∀ p, ¬ l.child.Contains p → ¬ (fp2Region (workAddress l site.output)).Contains p →
    after.cells p = before.cells p

theorem Step.keeps {l : Layout} (v : l.Valid) {site : Site} {m n : Arm64.Memory}
    (step : Step l site m n) (a : Operand) (other : a ≠ .scratch site.output) :
    read l n a = read l m a := by
  apply congrArg Crypto.BlsFp2Add.Coefficients.values
  apply fp2_bytes_agree _ _ (operand_valid v a)
  intro p hit
  have inside := operand_inside v a p hit
  have child : ¬ l.child.Contains p := by
    intro touched
    cases a
    · exact v.childLeft p ⟨touched, inside⟩
    · exact v.childRight p ⟨touched, inside⟩
    · exact v.childWork p ⟨touched, inside⟩
  apply step.cells p child
  intro output
  cases a with
  | left i => exact v.workLeft p ⟨operand_inside v (.scratch site.output) p output, inside⟩
  | right i => exact v.workRight p ⟨operand_inside v (.scratch site.output) p output, inside⟩
  | scratch j =>
    exact work_disjoint v site.output j (fun eq => other (congrArg Operand.scratch eq.symm)) p ⟨output, hit⟩

structure Values (l : Layout) (m : Arm64.Memory) (a b : Fin 3 → Pair) (work : Fin 8 → Option Pair) : Prop where
  left : ∀ i, read l m (.left i) = a i
  right : ∀ i, read l m (.right i) = b i
  scratch : ∀ i v, work i = some v → read l m (.scratch i) = v

private theorem Values.lookup {l m a b work} (agree : Values l m a b work) (x : Operand) {v : Pair}
    (available : x.read a b work = some v) : read l m x = v := by
  cases x
  · exact (agree.left _).trans (Option.some.inj available)
  · exact (agree.right _).trans (Option.some.inj available)
  · exact agree.scratch _ _ available

private theorem Values.binary {l m a b work} (agree : Values l m a b work)
    (op : Pair → Pair → Pair) (x y : Operand) {v : Pair}
    (evaluated : op <$> x.read a b work <*> y.read a b work = some v) :
    op (read l m x) (read l m y) = v := by
  cases e : x.read a b work with
  | none => rw [e] at evaluated; contradiction
  | some u =>
    cases f : y.read a b work with
    | none => rw [e, f] at evaluated; contradiction
    | some w =>
      rw [agree.lookup x e, agree.lookup y f]
      simpa [e, f] using evaluated

private theorem Values.evaluate {l m a b work} (agree : Values l m a b work) (op : Operation) {v : Pair}
    (evaluated : op.evaluate a b work = some v) : op.concrete l m = v := by
  cases op with
  | multiply x y => exact agree.binary product x y evaluated
  | add x y => exact agree.binary Crypto.BlsFp6Mul.add x y evaluated
  | subtract x y => exact agree.binary Crypto.BlsFp6Mul.subtract x y evaluated
  | nonresidue x =>
    change Crypto.BlsFp6Mul.nonresidue <$> x.read a b work = some v at evaluated
    change Crypto.BlsFp6Mul.nonresidue (read l m x) = v
    cases e : x.read a b work with
    | none => simp [e] at evaluated
    | some w =>
      rw [agree.lookup x e]
      simpa [e] using evaluated

theorem Values.next {l : Layout} (v : l.Valid) {m n : Arm64.Memory} {a b work} {site : Site}
    (agree : Values l m a b work) (step : Step l site m n) {result : Pair}
    (evaluated : site.operation.evaluate a b work = some result) :
    Values l n a b (fun i => if i = site.output then some result else work i) := by
  refine ⟨fun i => (step.keeps v (.left i) (by intro h; cases h)).trans (agree.left i),
    fun i => (step.keeps v (.right i) (by intro h; cases h)).trans (agree.right i), ?_⟩
  intro i out h
  by_cases eq : i = site.output
  · subst i
    have exactValue : result = out := by simpa using h
    exact step.value.trans ((agree.evaluate _ evaluated).trans exactValue)
  · exact (step.keeps v (.scratch i) (fun h => eq (Operand.scratch.inj h))).trans
      (agree.scratch i out (by simpa [eq] using h))

end Crypto.BlsFp6Mul
