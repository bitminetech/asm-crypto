import Proofs.BlsG1Affine.Flow

namespace Crypto.BlsG1Affine

def reduced (n : Nat) : Prop := n < Crypto.BlsFpNeg.modulus

def Operation.firstInput : Operation → Operand
  | .inverse a | .multiply a _ => a

def Operation.secondInput : Operation → Option Operand
  | .inverse _ => none
  | .multiply _ b => some b

def Operand.initialized (written : List Operand) (a : Operand) : Bool :=
  decide (a.buffer = .input) || written.contains a

def initialized : List Operand → List Site → Bool
  | _, [] => true
  | written, site :: rest =>
    site.operation.firstInput.initialized written &&
      site.operation.secondInput.all (Operand.initialized written) &&
      initialized (site.output :: written) rest

theorem calls_initialized : initialized [] calls = true := by decide +kernel

theorem Operation.evaluate_reduced (read : Operand → Nat) (op : Operation) :
    reduced (op.evaluate read) := by
  cases op with
  | inverse a => exact inverse_reduced (read a)
  | multiply a b => exact multiply_reduced _ _

structure ReducedMemory (read : S → Operand → Nat) (s : S) (written : List Operand) : Prop where
  input : ∀ i, reduced (read s (.input i))
  writtenValue : ∀ a, a ∈ written → reduced (read s a)

theorem ReducedMemory.ready {read : S → Operand → Nat} {s written}
    (checked : ReducedMemory read s written) (a : Operand)
    (available : a.initialized written = true) : reduced (read s a) := by
  simp only [Operand.initialized, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at available
  rcases available with input | allocated
  · cases a
    · exact checked.input _
    · contradiction
    · contradiction
  · exact checked.writtenValue a allocated

theorem ReducedMemory.next {read : S → Operand → Nat} {s t written site}
    (checked : ReducedMemory read s written) (step : Step read site s t)
    (writable : site.output.buffer ≠ .input) :
    ReducedMemory read t (site.output :: written) := by
  refine ⟨?_, ?_⟩
  · intro i
    have different : Operand.input i ≠ site.output := by
      intro same
      exact writable (same ▸ rfl)
    rw [step.keeps _ different]
    exact checked.input i
  · intro a allocated
    by_cases writtenNow : a = site.output
    · rw [writtenNow, step.value]
      exact site.operation.evaluate_reduced (read s)
    · rw [step.keeps _ writtenNow]
      exact checked.writtenValue a ((List.mem_cons.mp allocated).resolve_left writtenNow)

end Crypto.BlsG1Affine
