import Proofs.Ed25519PointDecode.RISCV64FieldArguments
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open Crypto.Poly1305.RISCV64 (Op PublicFlow observations publicPath public_path)

theorem observations_eq (ops : List Op) (s : CPU) :
    observePolyCode ops s = observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observePolyCode, observations, ih]

theorem stageObservations_paired (i : Fin candidateStages.size) {s t : CPU} (pc : s.pc = t.pc) :
    observePolyCode (stageCode i) s = observePolyCode (stageCode i) t := by
  have checked : ∀ j : Fin candidateStages.size, ∃ after, publicPath (stageCode j) [] = some after := by
    intro j
    fin_cases j <;> exact ⟨_, rfl⟩
  obtain ⟨after, check⟩ := checked i
  have publicFlow : PublicFlow [] s t := ⟨pc, fun r hit => nomatch hit⟩
  rw [observations_eq, observations_eq]
  exact (public_path check publicFlow).1

end Crypto.Ed25519.PointDecode.RISCV64
