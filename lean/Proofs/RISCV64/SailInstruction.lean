import Models.RISCV64SailProjection
import Proofs.RISCV64.SailControlFlow
import Proofs.RISCV64.SailPlacement
import Proofs.RISCV64.SailScheduling

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions

private theorem finishRegisters {m : Machine} {s : CPU} {i : instruction} {op : Op} {bytes : Nat}
    (view : StateAgrees m s) (same : ((⟨op,bytes⟩ : Instruction).step s).mem = s.mem)
    (exec : ∃ out, (retireScalar bytes i).run m = .ok true out ∧
      RegistersAgree out ((⟨op,bytes⟩ : Instruction).step s) ∧ out.mem = m.mem ∧
      SystemRegistersAgree m out) : RetiresAs m s i ⟨op,bytes⟩ := by
  obtain ⟨out, ran, regs, mem, sys⟩ := exec
  refine ⟨out, ran, ⟨regs, ?_⟩, sys⟩
  rw [same]
  exact view.ram.of_mem_eq mem

private theorem registersMemory {s : CPU} {i : instruction} {op : Op} {bytes : Nat}
    (form : arithmeticInstruction op = some i ∨ controlInstruction op = some i) :
    ((⟨op,bytes⟩ : Instruction).step s).mem = s.mem := by
  cases op
  case store => rcases form with impossible | impossible <;> cases impossible
  case branch => simp only [Instruction.step]; split <;> rfl
  all_goals rfl

private theorem baseArithmetic {op : Op} (valid : validOperands op = true) : arithmeticImmediate op := by
  cases op <;> simp_all [arithmeticImmediate, validOperands]

private theorem baseControl {s : CPU} {op : Op} (even : s.pc.toNat % 2 = 0)
    (valid : validOperands op = true) : controlImmediate s op := by
  cases op <;> simp_all [controlImmediate, validOperands, evenAddress_add even]

/-- Retire an upstream base instruction at its original instruction length. -/
theorem represented_retires {m : Machine} {s : CPU} {i : instruction} {op : Op} {bytes : Nat}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (valid : validOperands op = true) (form : represents i op)
    (data : ∀ a ∈ op.accesses s, DataPlacement a)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true) :
    RetiresAs m s i ⟨op,bytes⟩ ∧ NoRedirect (setNextPC m (s.advance bytes).pc) i := by
  let n := setNextPC m (s.advance bytes).pc
  have next : ScalarBoard n := board.of_system (SystemRegistersAgree.setNextPC m _)
  have nview : StateAgrees n s := ⟨view.regs.next _, view.ram.of_mem_eq rfl⟩
  rcases form with arithmetic | control | memory
  · refine ⟨?_, sha_arithmetic_noRedirect n s nview.regs op i arithmetic (baseArithmetic valid)⟩
    exact finishRegisters view (registersMemory (.inl arithmetic))
      (retireScalar_sha_arithmetic m s view.regs bytes op i arithmetic (baseArithmetic valid))
  · refine ⟨?_, sha_control_noRedirect n s nview.regs op i _ _ control (baseControl even valid)
      (lookup_setNextPC _ _) next.misa (by decide) next.privilege next.security⟩
    exact finishRegisters view (registersMemory (.inr control))
      (retireScalar_sha_control m s view.regs bytes op i _ control (baseControl even valid)
        board.misa (by decide) board.privilege board.security)
  · cases op <;> try (change (none : Option instruction) = some i at memory; cases memory)
    case load w d b imm =>
      obtain rfl := Option.some.inj memory
      let a := s.reg b + imm
      obtain ⟨place, aligned⟩ := data (.read a w) (by simp [Op.accesses, a])
      have read := permissions (.read a w) (by simp [Op.accesses, a])
      have field : (imm.setWidth 12).signExtend 64 = imm := beq_iff_eq.mp valid
      have effect := load_retiresAs m s view bytes d b (imm.setWidth 12) w
      have terminal := sha_load_noRedirect n s nview d b (imm.setWidth 12) w
      dsimp only at effect terminal
      rw [field] at effect terminal
      have phys := next.physical place aligned (Or.inl rfl)
      have ord := (next.ordinary place).1
      have allowed : s.mem.canRead a w.bytes = true := by
        simpa [Access.permitted, aligned] using read
      exact ⟨effect next.bare (next.data aligned) phys ord allowed,
        terminal next.bare (next.data aligned) phys ord allowed⟩
    case store w r b imm =>
      obtain rfl := Option.some.inj memory
      let a := s.reg b + imm
      obtain ⟨place, aligned⟩ := data (.write a w) (by simp [Op.accesses, a])
      have field : (imm.setWidth 12).signExtend 64 = imm := beq_iff_eq.mp valid
      have effect := store_retiresAs m s view bytes r b (imm.setWidth 12) w
      have terminal := sha_store_noRedirect n s nview r b (imm.setWidth 12) w
      dsimp only at effect terminal
      rw [field] at effect terminal
      have phys := next.physical place aligned (Or.inr (Or.inl rfl))
      have ord := (next.ordinary place).2
      exact ⟨effect next.bare (next.data aligned) phys ord, terminal next.bare (next.data aligned) phys ord⟩

/-- The original Sail AST retires to the symbolic result, including upstream
compressed expansion and the compressed no-operation encoding. -/
theorem projected_retires {m : Machine} {s : CPU} {i : instruction} {op : Op} {bytes : Nat}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (valid : validOperands op = true) (project : scalarOp i = some op)
    (data : ∀ a ∈ op.accesses s, DataPlacement a)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true) :
    RetiresAs m s i ⟨op,bytes⟩ := by
  unfold scalarOp at project
  split at project
  case h_1 raw =>
    obtain rfl := Option.some.inj project
    apply finishRegisters view rfl
    have eq : ((⟨.addi 0 0 0, bytes⟩ : Instruction).step s) = (s.advance bytes).put 0 0 := by
      simp [Instruction.step, show s.reg 0#5 = 0 from reg_zero s]
    rw [eq]
    exact retireGpr m s view.regs bytes (.Make_instruction_C (.C_NOP raw)) 0 0 rfl
  case h_2 =>
    split at project
    case h_1 base redirect =>
      obtain ⟨retires, terminal⟩ := represented_retires (bytes := bytes) board view even valid
        (scalar_represents base op project) data permissions
      apply RetiresTo.of_expansion view.regs _ terminal retires
      rw [executes_expanded redirect]
      rfl
    case h_2 =>
      exact (represented_retires board view even valid (scalar_represents _ op project) data permissions).1

end Crypto.RISCV64.SailPort
