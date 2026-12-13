import Proofs.ChaCha20.RISCV64XorStep

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Instruction)
open Crypto.HMACSHA256.RISCV64
  (HmacRoutine enterCode returnCode enteredFrame restoredFrame runOps runRange setPC)

private theorem execute_core (ops : List Crypto.HMACSHA256.RISCV64.Op) (s : CPU) :
    execute (ops.map Op.core) s = runOps ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op more ih =>
    change execute (more.map Op.core) (op.step s) = runOps more (op.step s)
    exact ih _

theorem enter_effect (s : CPU) :
    execute xorEnter s = execute inputSetup (enteredFrame .entry s) := by
  have frame := Crypto.HMACSHA256.RISCV64.enter_frame .entry s
  simp only [runRange, Crypto.HMACSHA256.RISCV64.entered_decoded, Option.map_some, Option.some.injEq] at frame
  simp only [xorEnter, execute, List.foldl_append]
  change execute inputSetup (execute ((enterCode .entry).map Op.core) s) = _
  rw [execute_core, frame]
  rfl

theorem setup_effect (s : CPU) :
    execute inputSetup s =
      setPC ((((((s.put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5)).put 19#5 (s.reg 12#5)).put
        20#5 (s.reg 13#5)).put 21#5 (s.reg 14#5)).put 22#5 (s.reg 15#5)) (s.pc + 12#64) := by
  simp (config := { decide := true }) [inputSetup, execute, xorMove, xorScalar, Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.reg, setPC, Vector.getElem_set, BitVec.add_assoc]

theorem input_guard (s : CPU) :
    execute [inputGuard] s = setPC s (s.pc + if s.reg 22#5 = 0 then 100#64 else 4#64) := by
  change (if Crypto.RISCV64.Branch.eq.taken (s.reg 22#5) (s.reg 0#5)
    then setPC s (s.pc + 100#64) else s.advance 4) = _
  rw [show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]
  by_cases empty : s.reg 22#5 = 0#64 <;>
    simp [Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.advance, setPC, empty]

def successState (s : CPU) : CPU := (s.advance 2).put 10#5 0#64

theorem xor_success_step (s : CPU) : xorSuccess.step s = successState s := by
  simp [xorSuccess, xorScalar, Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    successState]
  exact congrArg (fun v => (s.advance 2).put 10#5 v) (Crypto.RISCV64.reg_zero s)

set_option maxHeartbeats 3000000 in
theorem return_effect (s : CPU) : execute xorReturn s = restoredFrame .entry (successState s) := by
  have frame := Crypto.HMACSHA256.RISCV64.return_frame .entry (successState s)
  simp only [runRange, Crypto.HMACSHA256.RISCV64.returned_decoded, Option.map_some, Option.some.injEq] at frame
  simp only [xorReturn, execute, List.foldl_cons, xor_success_step]
  change execute ((returnCode .entry).map Op.core) (successState s) = _
  rw [execute_core, frame]

@[simp] theorem success_memory (s : CPU) : (successState s).mem = s.mem := rfl

@[simp] theorem success_sp (s : CPU) : (successState s).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [successState, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.reg, Vector.getElem_set]

def runEmptyXor (s : CPU) : CPU := execute xorReturn (execute [inputGuard] (execute xorEnter s))

attribute [local irreducible] restoredFrame successState in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem empty_xor (s : CPU) (length : s.reg 15#5 = 0) (aligned : (s.reg 1#5).toNat % 2 = 0) :
    (execute [inputGuard] (execute xorEnter s)).pc = s.pc + 0x8c#64 ∧
    (runEmptyXor s).reg 2#5 = s.reg 2#5 ∧
    (runEmptyXor s).pc = s.reg 1#5 ∧
    (∀ i : Fin 13, let r := (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register
      (runEmptyXor s).reg r = s.reg r) ∧
    (runEmptyXor s).mem = (enteredFrame .entry s).mem := by
  let body := execute [inputGuard] (execute xorEnter s)
  have sp : body.reg 2#5 = (enteredFrame .entry s).reg 2#5 := by
    simp (config := { decide := true }) [body, input_guard, enter_effect, setup_effect]
  have unchanged : body.mem = (enteredFrame .entry s).mem := by
    simp [body, input_guard, enter_effect, setup_effect]
  have zero : (execute xorEnter s).reg 22#5 = 0 := by
    rw [enter_effect, setup_effect]
    simp (config := { decide := true }) [Crypto.HMACSHA256.RISCV64.enteredFrame_reg, length]
  have atReturn : body.pc = s.pc + 0x8c#64 := by
    unfold body
    rw [input_guard, if_pos zero, enter_effect, setup_effect]
    simp [Crypto.HMACSHA256.RISCV64.enteredFrame_pc, BitVec.add_assoc]
  unfold runEmptyXor
  change body.pc = _ ∧ (execute xorReturn body).reg 2#5 = _ ∧ _
  rw [return_effect]
  let ready := successState body
  have rSP : ready.reg 2#5 = (enteredFrame .entry s).reg 2#5 := (success_sp body).trans sp
  have rMem : ready.mem = (enteredFrame .entry s).mem := (success_memory body).trans unchanged
  have ⟨stack, link, slots⟩ := Crypto.HMACSHA256.RISCV64.epilogue_restores
    .entry s ready rSP aligned (fun _ => congrArg (fun m : Arm64.Memory => m.cells _) rMem)
  refine ⟨atReturn, stack, link, slots, ?_⟩
  rw [Crypto.HMACSHA256.RISCV64.restoredFrame_memory, success_memory]
  exact unchanged

end Crypto.ChaCha20.RISCV64
