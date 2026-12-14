import Proofs.BlsFp12CyclotomicSquareStandard.Plan

namespace Crypto.BlsFp12CyclotomicSquareStandard

open Crypto.BlsFp6Mul (Pair add subtract product nonresidue reduced coefficients canonical)

def Operation.firstInput : Operation → Operand
  | .nonresidue a => a
  | .multiply a _ | .add a _ | .subtract a _ => a

def Operation.secondInput : Operation → Option Operand
  | .nonresidue _ => none
  | .multiply _ b | .add _ b | .subtract _ b => some b

def Operation.concrete (read : Operand → Pair) : Operation → Pair
  | .multiply a b => product (read a) (read b)
  | .add a b => Crypto.BlsFp6Mul.add (read a) (read b)
  | .subtract a b => Crypto.BlsFp6Mul.subtract (read a) (read b)
  | .nonresidue a => Crypto.BlsFp6Mul.nonresidue (read a)

def Operand.initialized (written : List (Fin 11)) : Operand → Bool
  | .input _ => true
  | .work i => written.contains i

def initialized : List (Fin 11) → List Site → Bool
  | _, [] => true
  | written, site :: rest =>
    (site.operation.firstInput.initialized written) &&
    (site.operation.secondInput.all (Operand.initialized written)) &&
    initialized (site.output :: written) rest

theorem plan_initialized : initialized [] plan = true := by decide +kernel

structure Step (read : S → Operand → Pair) (site : Site) (before after : S) : Prop where
  value : read after (.work site.output) = site.operation.concrete (read before)
  keeps : ∀ op, op ≠ .work site.output → read after op = read before op

inductive Flow (read : S → Operand → Pair) : List Site → S → S → Prop
  | nil (s) : Flow read [] s s
  | cons {sites : List Site} {site : Site} {before middle after : S} :
      Step read site before middle → Flow read sites middle after →
      Flow read (site :: sites) before after

structure Values (read : S → Operand → Pair) (s : S) (input : Bool × Fin 3 → Pair)
    (work : Fin 11 → Option Pair) : Prop where
  inputValue : ∀ i, read s (.input i) = input i
  workValue : ∀ i v, work i = some v → read s (.work i) = v

private theorem Values.lookup {read : S → Operand → Pair} {s input work}
    (agree : Values read s input work) (op : Operand) {v : Pair}
    (available : op.read input work = some v) : read s op = v := by
  cases op with
  | input i => exact (agree.inputValue i).trans (Option.some.inj available)
  | work i => exact agree.workValue i v available

private theorem Values.unary {read : S → Operand → Pair} {s input work}
    (agree : Values read s input work) (op : Pair → Pair) (a : Operand) {out : Pair}
    (eval : op <$> a.read input work = some out) : op (read s a) = out := by
  cases ready : a.read input work with
  | none => rw [ready] at eval; contradiction
  | some v =>
    rw [agree.lookup a ready]
    simpa [ready] using eval

private theorem Values.binary {read : S → Operand → Pair} {s input work}
    (agree : Values read s input work) (op : Pair → Pair → Pair) (a b : Operand) {out : Pair}
    (eval : op <$> a.read input work <*> b.read input work = some out) :
    op (read s a) (read s b) = out := by
  cases readyA : a.read input work with
  | none => rw [readyA] at eval; contradiction
  | some x =>
    cases readyB : b.read input work with
    | none => rw [readyA, readyB] at eval; contradiction
    | some y =>
      rw [agree.lookup a readyA, agree.lookup b readyB]
      simpa [readyA, readyB] using eval

private theorem Values.evaluate {read : S → Operand → Pair} {s input work}
    (agree : Values read s input work) (op : Operation) {out : Pair}
    (eval : op.evaluate input work = some out) : op.concrete (read s) = out := by
  cases op with
  | multiply a b => exact agree.binary product a b eval
  | add a b => exact agree.binary add a b eval
  | subtract a b => exact agree.binary subtract a b eval
  | nonresidue a => exact agree.unary nonresidue a eval

private theorem Values.next {read : S → Operand → Pair} {s next input work site out}
    (agree : Values read s input work) (step : Step read site s next)
    (eval : site.operation.evaluate input work = some out) :
    Values read next input (fun i => if i = site.output then some out else work i) := by
  refine ⟨fun i => (step.keeps (.input i) (by intro h; cases h)).trans (agree.inputValue i), ?_⟩
  intro i v kept
  by_cases eq : i = site.output
  · subst i
    have exactValue : out = v := by simpa using kept
    exact step.value.trans ((agree.evaluate _ eval).trans exactValue)
  · have other : Operand.work i ≠ .work site.output := fun same => eq (Operand.work.inj same)
    exact (step.keeps _ other).trans (agree.workValue i v (by simpa [eq] using kept))

theorem Flow.values {read : S → Operand → Pair} {sites first last}
    (path : Flow read sites first last) {input work done}
    (start : Values read first input work) (evaluated : runPlan input work sites = some done) :
    Values read last input done := by
  induction path generalizing work with
  | nil _ =>
    have eq : work = done := Option.some.inj evaluated
    exact eq ▸ start
  | @cons rest site _ _ _ step _ ih =>
    cases eval : site.operation.evaluate input work with
    | none => simp [runPlan, eval] at evaluated
    | some out =>
      apply ih (start.next step eval)
      simpa only [runPlan, eval, Option.bind_some] using evaluated

theorem Flow.reference {read : S → Operand → Pair} {start finish}
    (walk : Flow read plan start finish) (a : Inputs) (valid : canonicalInputs a)
    (before : ∀ i, read start (.input i) = inputs a i) :
    ((read finish (.work 5), read finish (.work 6), read finish (.work 7)),
      (read finish (.work 8), read finish (.work 9), read finish (.work 10))) = reference a := by
  let work : Fin 11 → Option Pair := fun _ => none
  have init : Values read start (inputs a) work := ⟨before, by simp [work]⟩
  have result := plan_reference a valid work
  cases eval : runPlan (inputs a) work plan with
  | none => rw [eval] at result; contradiction
  | some done =>
    have values := walk.values init eval
    rw [eval] at result
    simp only [Option.bind_some] at result
    cases e5 : done 5 with
    | none => simp [outputs, e5] at result
    | some x5 =>
      cases e6 : done 6 with
      | none => simp [outputs, e5, e6] at result
      | some x6 =>
        cases e7 : done 7 with
        | none => simp [outputs, e5, e6, e7] at result
        | some x7 =>
          cases e8 : done 8 with
          | none => simp [outputs, e5, e6, e7, e8] at result
          | some x8 =>
            cases e9 : done 9 with
            | none => simp [outputs, e5, e6, e7, e8, e9] at result
            | some x9 =>
              cases e10 : done 10 with
              | none => simp [outputs, e5, e6, e7, e8, e9, e10] at result
              | some x10 =>
                rw [values.workValue 5 x5 e5,
                    values.workValue 6 x6 e6,
                    values.workValue 7 x7 e7,
                    values.workValue 8 x8 e8,
                    values.workValue 9 x9 e9,
                    values.workValue 10 x10 e10]
                simpa [outputs, e5, e6, e7, e8, e9, e10] using result

end Crypto.BlsFp12CyclotomicSquareStandard
