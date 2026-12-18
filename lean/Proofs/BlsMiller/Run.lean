import Proofs.BlsMiller.MemoryPlan

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace Crypto.BlsMiller
open Crypto.BlsG2Double (Pair)
open Crypto.BlsFp6Mul (reduced)

/-- The checked site includes the instructions preparing the arguments,
    transfer target, and the continuation PC after the call. -/
structure Schedule where
  grant : Nat → Stage → Nat → Bool
  next : Nat → Nat

def Schedule.valid (code : Schedule) : List (Stage × Nat) → Nat → Nat → Bool
  | [], start, stop => start == stop
  | (s, site) :: tail, start, stop =>
    code.grant start s site && code.valid tail (code.next site) stop

def Canonical (slots : Slot → Option Pair) : Prop :=
  ∀ k x, slots k = some x → reduced x

structure Operands (l : Layout) (s : Stage) (m : Arm64.Memory) : Prop where
  leftFit : l.fits s.left
  rightFit : l.fits s.right
  left : reduced (slotValue l m s.left)
  right : reduced (slotValue l m s.right)
  scalar : reduced (scalarValue l m)

theorem Canonical.update {slots : Slot → Option Pair} (bounds : Canonical slots)
    (p a b : Pair) (s : Stage) :
    Canonical (fun k => if k = s.out then some (eval p s.op a b) else slots k) := by
  intro k x present
  dsimp only at present
  by_cases here : k = s.out
  · rw [if_pos here] at present
    rw [← Option.some.inj present]
    exact canonical _ _ _ _
  · rw [if_neg here] at present
    exact bounds _ _ present

variable {σ ι : Type}

structure Machine (σ ι : Type) where
  layout : Layout
  code : Schedule
  mem : σ → Arm64.Memory
  atOffset : σ → Nat → Prop
  trace : Stage → Nat → σ → List ι → σ → Prop

/-- An ISA supplies a replay of one call starting from its own PC,
    register and loading invariant. Every live argument is canonical. -/
def Machine.single (m : Machine σ ι) : Prop :=
  ∀ (s : Stage) (start site : Nat) (cpu : σ),
    m.code.grant start s site = true → m.atOffset cpu start →
    Operands m.layout s (m.mem cpu) →
    ∃ out events, m.trace s site cpu events out ∧
      StageEffect m.layout s (m.mem cpu) (m.mem out) ∧ m.atOffset out (m.code.next site)

inductive Walk (m : Machine σ ι) :
    List (Stage × Nat) → Nat → σ → List ι → σ → Prop where
  | nil {s : σ} {off : Nat} (ready : m.atOffset s off) : Walk m [] off s [] s
  | cons {s : Stage} {start site : Nat} {tail : List (Stage × Nat)}
      {a b c : σ} {first rest : List ι}
      (ready : m.atOffset a start) (check : m.code.grant start s site = true)
      (step : m.trace s site a first b)
      (later : Walk m tail (m.code.next site) b rest c) :
      Walk m ((s, site) :: tail) start a (first ++ rest) c

theorem Machine.run (m : Machine σ ι) (valid : m.layout.Valid) (single : m.single)
    {plan : List (Stage × Nat)} {cpu : σ} {start stop : Nat} {p : Pair}
    {slots result : Slot → Option Pair}
    (code : m.code.valid plan start stop = true) (ready : m.atOffset cpu start)
    (view : View m.layout (m.mem cpu) p slots)
    (scalar : reduced p) (bounds : Canonical slots)
    (computed : execute (eval p) (plan.map Prod.fst) slots = some result) :
    ∃ out events, Walk m plan start cpu events out ∧ m.atOffset out stop ∧
      View m.layout (m.mem out) p result ∧ Canonical result ∧
      PlanExecution m.layout (plan.map Prod.fst) (m.mem cpu) (m.mem out) := by
  induction plan generalizing cpu start slots with
  | nil =>
    have endPC : start = stop := beq_iff_eq.mp code
    have same : slots = result := Option.some.inj computed
    exact ⟨cpu, [], .nil ready, endPC ▸ ready, same ▸ view, same ▸ bounds, .nil _⟩
  | cons pair tail ih =>
    obtain ⟨s, site⟩ := pair
    rw [Schedule.valid, Bool.and_eq_true] at code
    cases ha : slots s.left with
    | none => simp [execute, ha] at computed
    | some a =>
      cases hb : slots s.right with
      | none => simp [execute, ha, hb] at computed
      | some b =>
        obtain ⟨fa, va⟩ := view.read _ _ ha
        obtain ⟨fb, vb⟩ := view.read _ _ hb
        have operands : Operands m.layout s (m.mem cpu) :=
          ⟨fa, fb, va.symm ▸ bounds _ _ ha, vb.symm ▸ bounds _ _ hb, view.scalar.symm ▸ scalar⟩
        obtain ⟨mid, head, trace, effect, next⟩ := single s start site cpu code.1 ready operands
        obtain ⟨out, rest, walk, done, final, reducedOut, writes⟩ :=
          ih code.2 next (effect.updates valid view ha hb) (bounds.update p a b s)
            (by simpa [execute, ha, hb] using computed)
        exact ⟨out, head ++ rest, .cons ready code.1 trace walk, done, final, reducedOut, .cons effect writes⟩

#print axioms Canonical.update
#print axioms Machine.run

end Crypto.BlsMiller
