import Proofs.BlsFp6Mul.CallSites
import Proofs.BlsFp6Mul.Commit

namespace Crypto.BlsFp6Mul

def Operand.initialized (written : List (Fin 8)) : Operand → Bool
  | .left _ | .right _ => true
  | .scratch i => written.contains i

def initialized : List (Fin 8) → List (Site × Nat) → Bool
  | _, [] => true
  | written, (site, _) :: tail =>
    (site.operation.inputs.all (Operand.initialized written)) &&
      initialized (site.output :: written) tail

structure CanonicalMemory (l : Layout) (mem : Arm64.Memory) (written : List (Fin 8)) : Prop where
  left : ∀ i, reduced (read l mem (.left i))
  right : ∀ i, reduced (read l mem (.right i))
  scratch : ∀ i, i ∈ written → reduced (read l mem (.scratch i))

theorem CanonicalMemory.read_ready {l mem written} (h : CanonicalMemory l mem written)
    (a : Operand) (held : Operand.initialized written a = true) : reduced (read l mem a) := by
  cases a
  · exact h.left _
  · exact h.right _
  · exact h.scratch _ (List.contains_iff_mem.mp held)

private theorem concrete_reduced (l : Layout) (m : Arm64.Memory) (op : Operation) :
    reduced (op.concrete l m) := by
  cases op
  · exact product_reduced _ _
  · exact add_reduced _ _
  · exact subtract_reduced _ _
  · exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem CanonicalMemory.after_step {l m n written site} (h : CanonicalMemory l m written)
    (valid : l.Valid) (step : Step l site m n) : CanonicalMemory l n (site.output :: written) := by
  refine ⟨fun i => step.keeps valid (.left i) (by intro bad; cases bad) ▸ h.left i,
    fun i => step.keeps valid (.right i) (by intro bad; cases bad) ▸ h.right i, ?_⟩
  intro i held
  by_cases atOutput : i = site.output
  · subst i
    rw [step.value]
    exact concrete_reduced _ _ _
  · rw [step.keeps valid (.scratch i) (fun h => atOutput (Operand.scratch.inj h))]
    exact h.scratch _ ((List.mem_cons.mp held).resolve_left atOutput)

open Crypto.BlsFp6Neg (readFp2 readFp6)

theorem read_coefficients (m : Arm64.Memory) (p : Crypto.Poly1305.Word) (i : Fin 3) :
    (readFp2 m (inputAddress p i)).values = coefficients (readFp6 m p).bytes i := by
  fin_cases i <;> simp only [coefficients, BlsFp6Neg.Coefficients.bytes, readFp6,
    BlsFp6Neg.gatherFp6, BlsFp6Neg.coefficientRegion, inputAddress] <;>
    simp only [BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes,
      BlsFp2Add.Coefficients.values, BlsFpNeg.ofLE_words, BlsFp6Neg.coefficientOffset] <;> rfl


end Crypto.BlsFp6Mul
