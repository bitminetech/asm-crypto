import Proofs.BlsFp12Square.Flow

namespace Crypto.BlsFp12Square

open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp12Mul (coefficientAt validated_output)

def IsScratch : Operand → Prop
  | .scratch _ => True
  | _ => False

instance (a : Operand) : Decidable (IsScratch a) := by
  cases a <;> unfold IsScratch <;> infer_instance

theorem scratch_operand {a : Operand} (h : IsScratch a) : ∃ i, a = .scratch i := by
  cases a <;> first | exact False.elim h | exact ⟨_, rfl⟩

def supportedSite : Site → Prop
  | ⟨.scratch _, _⟩ => True
  | ⟨.result _, .add a b⟩ | ⟨.result _, .subtract a b⟩ => IsScratch a ∧ IsScratch b
  | ⟨.result _, _⟩ => False

instance (s : Site) : Decidable (supportedSite s) := by
  rcases s with ⟨d, op⟩
  cases d <;> cases op <;> unfold supportedSite <;> infer_instance

structure Ready (l : Layout) (m : Arm64.Memory) (op : Operation) : Prop where
  first : (readFp6 m ((Operation.firstArg op).address l)).canonical
  second : ∀ b, Operation.secondArg op = some b → (readFp6 m (b.address l)).canonical

def writtenAfter (site : Site) (written : List (Fin 3)) : List (Fin 3) :=
  match site.destination with
  | .scratch i => i :: written
  | .result _ => written

def readsInputAfter (site : Site) (live : Bool) : Bool :=
  match site.destination with
  | .scratch _ => live
  | .result _ => false

def operandReady (written : List (Fin 3)) (live : Bool) : Operand → Bool
  | .input _ => live
  | .scratch i => written.contains i

def checkedStages (written : List (Fin 3)) (live : Bool) : List (Site × Nat) → Bool
  | [] => true
  | (site, _) :: tail =>
    decide (supportedSite site) &&
      operandReady written live (Operation.firstArg site.operation) &&
      (Operation.secondArg site.operation).all (operandReady written live) &&
      checkedStages (writtenAfter site written) (readsInputAfter site live) tail

structure CanonicalMemory (l : Layout) (m : Arm64.Memory) (written : List (Fin 3)) (live : Bool) : Prop where
  input : live = true → ∀ i, (readFp6 m (coefficientAt l.input i)).canonical
  scratch : ∀ i ∈ written, (readFp6 m (workAt l i)).canonical

theorem CanonicalMemory.ready {l m written live} (h : CanonicalMemory l m written live) (a : Operand)
    (initialized : operandReady written live a = true) : (readFp6 m (a.address l)).canonical := by
  cases a with
  | input i => exact h.input initialized i
  | scratch i => exact h.scratch i (List.contains_iff_mem.mp initialized)

theorem CanonicalMemory.advance {l m n written live site} (h : CanonicalMemory l m written live)
    (v : l.Valid) (step : Step l site m n) :
    CanonicalMemory l n (writtenAfter site written) (readsInputAfter site live) := by
  rcases site with ⟨dest, op⟩
  cases dest with
  | scratch i =>
    refine ⟨fun active j => (step.scratch_input v j).symm ▸ h.input active j, ?_⟩
    intro j ready
    by_cases same : i = j
    · subst j
      exact validated_output _ _ step.value
    · rw [step.scratch_other v (Ne.symm same)]
      exact h.scratch j ((List.mem_cons.mp ready).resolve_left (Ne.symm same))
  | result i =>
    refine ⟨?_, ?_⟩
    · intro active
      cases active
    · intro j ready
      rw [step.result_work v j]
      exact h.scratch j ready

end Crypto.BlsFp12Square
