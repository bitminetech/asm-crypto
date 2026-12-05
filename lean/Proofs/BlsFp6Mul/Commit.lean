import Proofs.BlsFp6Mul.Memory
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFp6Mul

open Crypto.BlsFp6Neg (readFp2 readFp6 gatherFp6 Coefficients)
open Crypto.BlsFp12Conjugate (Word copyWords copied_word)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)

private theorem limb (m : Arm64.Memory) (p : Word) (i : Fin 6) :
    nthWord (readWords m p) i.val = m.read64 (p + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i
  · exact (congrArg m.read64 (BitVec.add_zero p)).symm
  all_goals rfl

private theorem copied_pair (m : Arm64.Memory) (dst src : Word) (off : Nat) (fit : off + 12 ≤ 36) :
    readFp2 (copyWords m dst src 36) (dst + BitVec.ofNat 64 (8 * off)) =
      readFp2 m (src + BitVec.ofNat 64 (8 * off)) := by
  have lane (base : Nat) (fits : base + 6 ≤ 36) :
      readWords (copyWords m dst src 36) (dst + BitVec.ofNat 64 (8 * base)) =
        readWords m (src + BitVec.ofNat 64 (8 * base)) := by
    apply words_from_read
    intro i
    simp only [limb, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    exact copied_word _ _ _ _ _ (by have := i.isLt; omega) (by decide)
  have high := lane (off + 6) (by omega)
  rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at high
  exact congrArg₂ Crypto.BlsFp2Add.Coefficients.mk (lane off (by omega)) high

def commit (l : Layout) (m : Arm64.Memory) : Arm64.Memory :=
  copyWords m l.result (workAddress l 5) 36

theorem committed_coefficients (l : Layout) (m : Arm64.Memory) :
    readFp6 (commit l m) l.result =
      ⟨readFp2 m (workAddress l 5), readFp2 m (workAddress l 6), readFp2 m (workAddress l 7)⟩ := by
  have low := copied_pair m l.result (workAddress l 5) 0 (by decide)
  have middle := copied_pair m l.result (workAddress l 5) 12 (by decide)
  have high := copied_pair m l.result (workAddress l 5) 24 (by decide)
  change readFp2 (commit l m) (l.result + 0#64) = readFp2 m (workAddress l 5 + 0#64) at low
  change readFp2 (commit l m) (l.result + 96#64) = readFp2 m (workAddress l 5 + 96#64) at middle
  change readFp2 (commit l m) (l.result + 192#64) = readFp2 m (workAddress l 5 + 192#64) at high
  change Coefficients.mk (readFp2 (commit l m) (l.result + 0#64))
    (readFp2 (commit l m) (l.result + 96#64)) (readFp2 (commit l m) (l.result + 192#64)) = _
  rw [low, middle, high, BitVec.add_zero]
  simp only [workAddress, BitVec.add_assoc]
  rfl

inductive Flow (l : Layout) : List Site → Arm64.Memory → Arm64.Memory → Prop where
  | nil (m) : Flow l [] m m
  | step {site rest m n out} : Step l site m n → Flow l rest n out → Flow l (site :: rest) m out

private theorem flow_values {l : Layout} (valid : l.Valid) {sites m n}
    (flow : Flow l sites m n) {a b work final} (before : Values l m a b work)
    (evaluated : runPlan a b work sites = some final) : Values l n a b final := by
  induction flow generalizing work final with
  | nil => exact (Option.some.inj evaluated) ▸ before
  | @step site rest m mid out write tail ih =>
    cases h : site.operation.evaluate a b work with
    | none => simp [runPlan, h] at evaluated
    | some result =>
      exact ih (before.next valid write h) (by simpa [runPlan, h] using evaluated)

theorem flow_reference {l : Layout} (valid : l.Valid) {m n}
    (flow : Flow l plan m n) (a b : Crypto.BlsFp6Neg.Element)
    (aValid : canonical a) (bValid : canonical b)
    (left : ∀ i, read l m (.left i) = coefficients a i)
    (right : ∀ i, read l m (.right i) = coefficients b i) :
    (readFp6 (commit l n) l.result).values = ethlibReference a b := by
  let work : Fin 8 → Option Pair := fun _ => none
  have input : Values l m (coefficients a) (coefficients b) work :=
    ⟨left, right, fun _ _ h => by cases h⟩
  have checked := plan_reference a b work
  cases step : runPlan (coefficients a) (coefficients b) work plan with
  | none => simp [step] at checked
  | some final =>
    have relation := flow_values valid flow input step
    rw [step] at checked
    change outputs final = some (reference a b) at checked
    cases low : final 5 with
    | none => simp [outputs, low] at checked; contradiction
    | some c0 =>
      cases middle : final 6 with
      | none => simp [outputs, low, middle] at checked; contradiction
      | some c1 =>
        cases high : final 7 with
        | none => simp [outputs, low, middle, high] at checked; contradiction
        | some c2 =>
          have value : (c0, c1, c2) = reference a b := by simpa [outputs, low, middle, high] using checked
          rw [committed_coefficients, ethlib_agreement a b aValid bValid, ← value]
          exact congrArg₂ Prod.mk (relation.scratch 5 c0 low)
            (congrArg₂ Prod.mk (relation.scratch 6 c1 middle) (relation.scratch 7 c2 high))

end Crypto.BlsFp6Mul
