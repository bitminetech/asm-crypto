import Proofs.BlsMillerAdd.Output

set_option autoImplicit false
set_option maxRecDepth 22000
namespace Crypto.BlsMillerAdd

open Crypto.BlsMiller
open Crypto.BlsG2Double (pointValue readPoint)

theorem run_line {σ ι : Type} {m : Machine σ ι} {cpu : σ} {plan : List (Stage × Nat)}
    {start stop : Nat} (add : m.layout.addition = true) (v : m.layout.Valid) (single : m.single)
    (h : Inputs m.layout (m.mem cpu)) (entry : m.atOffset cpu start)
    (code : m.code.valid plan start stop = true) (sites : plan.map Prod.fst = stages) :
    ∃ out trace, Walk m plan start cpu trace out ∧ m.atOffset out stop ∧
      PlanExecution m.layout stages (m.mem cpu) (m.mem out) ∧
      pointValue (m.mem out) m.layout.line = (result m.layout (m.mem cpu)).line ∧
      readPoint (m.mem out) m.layout.t = readPoint (m.mem cpu) m.layout.t ∧
      readQ (m.mem out) m.layout.q = readQ (m.mem cpu) m.layout.q := by
  obtain ⟨slots, eq, line⟩ :=
    Option.bind_eq_some_iff.mp (line_computation (m := m.mem cpu) add)
  obtain ⟨out, trace, walk, done, view, _, effects⟩ :=
    native_run m v single code entry h (result := slots) (by rw [sites]; exact eq)
  rw [sites] at effects
  exact ⟨out, trace, walk, done, effects, view.line line,
    state_preserved effects v, affine_preserved effects v add⟩

#print axioms run_line

end Crypto.BlsMillerAdd
