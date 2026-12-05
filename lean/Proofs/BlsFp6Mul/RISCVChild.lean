import Proofs.BlsFp6Mul.RISCVAdd
import Proofs.BlsFp6Mul.RISCVSub
import Proofs.BlsFp6Mul.RISCVNonresidue
import Proofs.BlsFp6Mul.RISCVStages

namespace Crypto.BlsFp6Mul.RISCV64

open Crypto.RISCV64 (Access CPU Addr)

inductive ChildTrace (s : CPU) : Operation → List (List Access) → Prop where
  | multiply {a b : Operand} {base : Addr} (c : BlsFp2Mul.RISCV64.Invocation base)
      (matchInput : c.cpu = view (BlsFp2Mul.RISCV64.parameters s) s) :
      ChildTrace s (.multiply a b) (BlsFp2Mul.RISCV64.trace c.cpu)
  | add {start : CPU} {i : Fin 8} {a b : Operand}
      (bound : BlsFp2Add.RISCV64.Boundary (view (childScope start ⟨i, .add a b⟩) s)) :
      ChildTrace s (.add a b) (BlsFp2Add.RISCV64.observation (view (childScope start ⟨i, .add a b⟩) s))
  | subtract {start : CPU} {i : Fin 8} {a b : Operand}
      (bound : BlsFp2Sub.RISCV64.Boundary (view (childScope start ⟨i, .subtract a b⟩) s)) :
      ChildTrace s (.subtract a b)
        (BlsFp2Sub.RISCV64.observation (view (childScope start ⟨i, .subtract a b⟩) s))
  | nonresidue {start : CPU} {i : Fin 8} {a : Operand}
      (bound : BlsFp2MulNr.RISCV64.Boundary (view (childScope start ⟨i, .nonresidue a⟩) s)) :
      ChildTrace s (.nonresidue a)
        (BlsFp2MulNr.RISCV64.observation (view (childScope start ⟨i, .nonresidue a⟩) s))

set_option maxRecDepth 18000 in
theorem child_execution : ChildExecutor ChildTrace := by
  intro base c s site placed ctx located ready
  rcases site with ⟨i, op⟩
  cases op with
  | multiply a b =>
    have l := ready a (by simp [Operation.inputs])
    have r := ready b (by simp [Operation.inputs])
    obtain ⟨out, events, path, step, ret, sp, saved, platform, rfl⟩ :=
      multiply_execution c placed ctx i a b located l r
    let child := nested_multiply_inputs c placed ctx i a b located l r
    exact ⟨out, _, ⟨path, step, ret, sp, saved, platform⟩, .multiply child rfl⟩
  | add a b =>
    have l := ready a (by simp [Operation.inputs])
    have r := ready b (by simp [Operation.inputs])
    obtain ⟨bnd, _, _⟩ := Add.inputs c placed ctx i a b located l r
    obtain ⟨out, path, step, ret, sp, saved, platform⟩ := Add.execute c placed ctx i a b located l r
    exact ⟨out, _, ⟨path, step, ret, sp, saved, platform⟩, .add bnd⟩
  | subtract a b =>
    have l := ready a (by simp [Operation.inputs])
    have r := ready b (by simp [Operation.inputs])
    obtain ⟨bnd, _, _⟩ := Sub.inputs c placed ctx i a b located l r
    obtain ⟨out, path, step, ret, sp, saved, platform⟩ := Sub.execute c placed ctx i a b located l r
    exact ⟨out, _, ⟨path, step, ret, sp, saved, platform⟩, .subtract bnd⟩
  | nonresidue a =>
    have l := ready a (by simp [Operation.inputs])
    obtain ⟨bnd, _, _⟩ := Nonresidue.inputs c placed ctx i a located l
    obtain ⟨out, path, step, ret, sp, saved, platform⟩ := Nonresidue.execute c placed ctx i a located l
    exact ⟨out, _, ⟨path, step, ret, sp, saved, platform⟩, .nonresidue bnd⟩

end Crypto.BlsFp6Mul.RISCV64
