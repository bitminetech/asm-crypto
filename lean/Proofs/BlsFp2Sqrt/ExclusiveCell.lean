import Proofs.BlsFp6Mul.RISCVMemoryView

namespace Crypto.BlsFp2Sqrt
open Crypto.Baseline
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm)

theorem exclusive_cell {sc : BorrowScope} {p : BitVec 64} (h : sc.exclusive p) (m : Arm64.Memory) :
    (restrictMem sc m).cells p = m.cells p := by
  classical
  have held : sc.protected p := .inr h
  simp only [restrictMem]
  cases eq : m.cells p with
  | none => rfl
  | some cell =>
    rcases cell with ⟨_ | flags, byte⟩
    · simp [restrictPerm, held]
    · cases flags; simp [restrictPerm, held, h]

end Crypto.BlsFp2Sqrt
