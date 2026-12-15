import Proofs.BlsG2Add.RISCVAdd
import Proofs.BlsG2Add.RISCVSub
import Proofs.BlsG2Add.RISCVSquare
import Proofs.BlsG2Add.RISCVMul

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.BlsG2Double (Callee residue pointRegion)

open Crypto.RISCV64 (CPU Access Addr)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

noncomputable def leafEvents (s : CPU) (stage : Stage) : List (List Access) :=
  match Stage.callee stage with
  | .add => BlsFp2AddStandard.RISCV64.trace s
  | .sub => BlsFp2SubStandard.RISCV64.trace s
  | .mul => BlsFp2MulStandard.RISCV64.trace (view (BlsFp2MulStandard.RISCV64.parameters s) s)
  | .square => BlsFp2SquareStandard.RISCV64.trace (view (BlsFp2SquareStandard.RISCV64.parameters s) s)

theorem run_child {base : Addr} (c : Invocation base) {s : CPU} (stage : Stage)
    (placed : Placed c.cpu s) (ctx : Context c.cpu s) (go : Located c.cpu s stage)
    (fresh : stage.fresh)
    (lhs : reduced (operandValue (layout c.cpu) s.mem stage.left))
    (rhs : reduced (operandValue (layout c.cpu) s.mem stage.right)) :
    ∃ out, Path c.cpu s (leafEvents s stage) out ∧
      StageEffect (layout c.cpu) stage s.mem out.mem ∧
      out.pc = s.reg 1 ∧ out.reg 2 = (layout c.cpu).work ∧
      (∀ k : Fin 13, out.reg (frameSlot k.val).register = s.reg (frameSlot k.val).register) ∧
      (out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4) := by
  obtain ⟨op, i, a, b⟩ := stage
  cases op with
  | add => exact ⟨_, Add.execute c placed ctx i a b go fresh lhs rhs⟩
  | sub => exact ⟨_, Sub.execute c placed ctx i a b go fresh lhs rhs⟩
  | mul =>
    by_cases same : a = b
    · subst b
      obtain ⟨out, path, step, ret, sp, regs, sys⟩ := Square.execute c placed ctx i a go fresh lhs
      refine ⟨out, ?_, step, ret, sp, regs, sys⟩
      simpa only [leafEvents, Stage.callee, if_pos rfl] using path
    · obtain ⟨out, path, step, ret, sp, regs, sys⟩ :=
        Mul.execute c placed ctx i a b same go fresh lhs rhs
      refine ⟨out, ?_, step, ret, sp, regs, sys⟩
      simpa only [leafEvents, Stage.callee, if_neg same] using path

end Crypto.BlsG2Add.RISCV64
