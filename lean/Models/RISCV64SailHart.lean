import LeanRV64D.Step
import Models.RISCV64Sail

/-! The upstream single-hart step, instantiated with the scalar instruction set. -/
namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions

/- Abstract one named dependency of a pinned Lean definition. Applying the
result to the original dependency must recover the upstream body by reflexivity. -/
open Lean Elab Term Meta in
local elab "abstractDependency% " body:ident dependency:ident : term => do
  let defn ← getConstInfoDefn (← resolveGlobalConstNoOverload body)
  let name ← resolveGlobalConstNoOverload dependency
  let original := Lean.mkConst name
  withLocalDeclD `component (← inferType original) fun arg => do
    let value := defn.value.replace fun e => if e == original then some arg else none
    if value == defn.value then throwErrorAt dependency "no occurrence in the upstream definition"
    mkLambdaFVars #[arg] value

noncomputable section

def activeWith : (instruction → SailM ExecutionResult) → Nat → SailM Step :=
  abstractDependency% run_hart_active execute

def stepWith : (Nat → SailM Step) → Nat → Bool → SailM Bool :=
  abstractDependency% try_step run_hart_active

-- Check every accepted scalar case against the original upstream dispatcher.
set_option maxRecDepth 65536 in
example {i : instruction} {action : SailM ExecutionResult}
    (accepted : executeScalar i = some action) : execute i = action := by
  unfold executeScalar at accepted
  split at accepted <;> first | exact Option.some.inj accepted | cases accepted

-- These reflexivity checks compare the *whole* imported bodies, including
-- the interrupt, fetch, decode, trap, PC and retirement-counter paths.
example : activeWith execute = run_hart_active := rfl
example : stepWith run_hart_active = try_step := rfl

def activeScalar := activeWith executeSupported

/-- One Sail hart step; the Boolean result has the upstream waiting-state meaning. -/
def hartStep := stepWith activeScalar

end
end Crypto.RISCV64.SailPort
