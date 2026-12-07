import Proofs.P256PointLoad.RISCVEntry
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.HMACSHA256.RISCV64 (enterCode returnCode runRange runOps entered_decoded returned_decoded
  enteredFrame enteredFrame_reg enteredFrame_sp enteredFrame_pc enteredFrame_outside enter_frame
  restoredFrame restoredFrame_memory returned_other_register return_frame epilogue_restores frameSlot)

set_option maxRecDepth 13500
set_option maxHeartbeats 5700000

private def frameOp (op : Crypto.HMACSHA256.RISCV64.Op) : Op := .core (.core op)

private theorem run_frame_ops (code : List Crypto.HMACSHA256.RISCV64.Op) (s : CPU) :
    execute (code.map frameOp) s = runOps code s := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change execute (tail.map frameOp) (op.step s) = runOps tail (op.step s)
    exact ih _

theorem enter_effect (s : CPU) : execute enter s = enteredFrame .finish s := by
  have code : enter = (enterCode .finish).map frameOp := by decide +kernel
  have executed := enter_frame .finish s
  unfold runRange at executed
  rw [entered_decoded] at executed
  rw [code, run_frame_ops]
  exact Option.some.inj executed

private theorem leave_effect (s : CPU) : execute leave s = restoredFrame .finish s := by
  have code : leave = (returnCode .finish).map frameOp := by decide +kernel
  have executed := return_frame .finish s
  unfold runRange at executed
  rw [returned_decoded] at executed
  rw [code, run_frame_ops]
  exact Option.some.inj executed

def tagDispatch (s : CPU) : CPU := execute (enter ++ setup ++ testTag) s

structure EntryEffect (s t : CPU) : Prop where
  input : t.reg 18 = s.reg 10
  output : t.reg 9 = s.reg 11
  pool : t.reg 27 = s.pc + 4840#64
  status : t.reg 10 = 5#64
  stack : t.reg 2 = s.reg 2 - 240#64
  memory : t.mem = (enteredFrame .finish s).mem
  pc : t.pc = s.pc + (if s.mem.read8 (s.reg 10) = 4#8 then 52#64 else 1012#64)

theorem tag_dispatch_effect (s : CPU)
    (nonalias : 104 ≤ (s.reg 10 - (s.reg 2 - 240#64 + 128#64)).toNat) :
    EntryEffect s (tagDispatch s) := by
  let frame := enteredFrame .finish s
  let prepared := execute setup frame
  have prep := setup_effect frame
  have src : prepared.reg 18 = s.reg 10 := prep.input.trans (enteredFrame_reg _ _ 10 (by decide))
  have dst : prepared.reg 9 = s.reg 11 := prep.output.trans (enteredFrame_reg _ _ 11 (by decide))
  have sp : prepared.reg 2 = s.reg 2 - 240#64 := prep.stack.trans (enteredFrame_sp .finish s)
  have position : prepared.pc = s.pc + 42#64 := by
    rw [prep.pc, enteredFrame_pc, BitVec.add_assoc]
    rfl
  have decision := tag_decision prepared
  have remains : prepared.mem.read8 (prepared.reg 18) = s.mem.read8 (s.reg 10) := by
    rw [src, prep.memory]
    unfold Arm64.Memory.read8
    rw [enteredFrame_outside .finish s _ nonalias]
  unfold tagDispatch
  rw [execute_append, execute_append, enter_effect]
  refine ⟨decision.input.trans src, decision.output.trans dst, ?_, decision.code.trans prep.code,
    decision.stack.trans sp, decision.memory.trans prep.memory, ?_⟩
  · rw [decision.pool, prep.pool, enteredFrame_pc, BitVec.add_assoc]
    rfl
  · rw [decision.pc, position, remains]
    split <;> rw [BitVec.add_assoc] <;> rfl

structure Returned (initial body out : CPU) : Prop where
  stack : out.reg 2 = initial.reg 2
  pc : out.pc = initial.reg 1
  restored : ∀ i : Fin 13, out.reg (frameSlot i.val).register = initial.reg (frameSlot i.val).register
  memory : out.mem = body.mem
  status : out.reg 10 = body.reg 10

theorem return_effect (s body : CPU) (sp : body.reg 2 = s.reg 2 - 240#64)
    (link : (s.reg 1).toNat % 2 = 0)
    (saved : ∀ i : Fin 104, let p := body.reg 2 + BitVec.ofNat 64 (128 + i.val)
      body.mem.cells p = (enteredFrame .finish s).mem.cells p) :
    Returned s body (execute leave body) := by
  rw [leave_effect]
  have sameSp := sp.trans (enteredFrame_sp .finish s).symm
  obtain ⟨stack, pc, registers⟩ := epilogue_restores .finish s body sameSp link saved
  exact ⟨stack, pc, registers, restoredFrame_memory .finish body,
    returned_other_register .finish body 10 (by decide) (by decide)⟩

end Crypto.P256.PointLoad.RISCV64
