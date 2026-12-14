import Proofs.BlsFp12Frobenius.X86Context

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (DataByte)
open Crypto.Poly1305.X86_64 (operationChecked)
open Crypto.ChaCha20.X86_64 (execute)

theorem no_data_grants (a : Authority) (ops : List Instr)
    (pure : ∀ i ∈ ops, ∀ s, wrapperAccesses s i = some []) (s : Cpu) :
    DataGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i tail ih =>
    exact ⟨⟨[], pure i (by simp) s, by simp⟩, ih (fun op h => pure op (by simp [h])) _⟩

theorem prepare_negate_grants (a : Authority) (s : Cpu) : DataGrants a readyNegate s := by
  apply no_data_grants
  intro i h t
  simp only [readyNegate, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> rfl

theorem prepare_multiply_grants (a : Authority) (s : Cpu) : DataGrants a readyMultiply s := by
  apply no_data_grants
  intro i h t
  simp only [readyMultiply, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem count_grants (a : Authority) (s : Cpu) : DataGrants a count s := by
  apply no_data_grants
  intro i h t
  simp only [count, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

theorem scoped_read_window {base : Val} (c : Invocation base) (t : Table) (off n : Nat)
    (fits : off + n ≤ (t.region base).bytes) (p : Val)
    (held : DataByte ⟨false, (t.region base).base + BitVec.ofNat 64 off, n⟩ p) :
    canonical p = true ∧ c.authority.readable p := by
  obtain ⟨j, jfits, rfl⟩ := held
  change j < n at jfits
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.tableRead t _ (caller_region_contains_offset _ (c.tableValid t) _ (by omega))

end Crypto.BlsFp12Frobenius.X86_64
