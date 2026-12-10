import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsG1Mul.RISCVStandardLinked

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU)
open Crypto.BlsFp6Mul.RISCV64 (view restore_replay)

theorem restore_double_path {scope : BorrowScope} {start small output : CPU}
    {events : List (List Crypto.RISCV64.Access)}
    (path : Crypto.BlsG1Double.Standard.RISCV64.Path start small events output)
    (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Crypto.BlsG1Double.Standard.RISCV64.Path start actual events out ∧
      output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | segment image lead _ ih =>
    obtain ⟨mid, head, eq, changes⟩ := restore_replay lead actual seen
    obtain ⟨out, tail, final, remaining⟩ := ih mid eq
    exact ⟨out, .segment image head tail, final, fun p away => (remaining p away).trans (changes p away)⟩

theorem restore_add_path {scope : BorrowScope} {start small output : CPU}
    {events : List (List Crypto.RISCV64.Access)}
    (path : Crypto.BlsG1Add.Standard.RISCV64.Path start small events output)
    (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Crypto.BlsG1Add.Standard.RISCV64.Path start actual events out ∧
      output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | segment image lead _ ih =>
    obtain ⟨mid, head, eq, changes⟩ := restore_replay lead actual seen
    obtain ⟨out, tail, final, remaining⟩ := ih mid eq
    exact ⟨out, .segment image head tail, final, fun p away => (remaining p away).trans (changes p away)⟩

#print axioms restore_double_path
#print axioms restore_add_path
end Crypto.BlsG1Mul.Standard.RISCV64
