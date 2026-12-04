import Models.RISCV64Sail
import Models.RISCV64SailRegisters

/-! The architectural PC update on normal and compressed Sail retirement. -/

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

theorem run_retireScalar (m m' : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (i : instruction) (target : Addr)
    (hrun : (executeSupported i).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.Retire_Success ()) m')
    (htarget : m'.regs.get? .nextPC = some target) :
    (retireScalar bytes i).run m = .ok true (setPC m' target) := by
  simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc, hrun, run_pure,
    run_tick_pc _ _ htarget]

theorem run_retireScalar_expanded (m m' : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (i expanded : instruction) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.ExecuteAs expanded) (setNextPC m (s.pc + BitVec.ofNat 64 bytes)))
    (hrun : (executeSupported expanded).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.Retire_Success ()) m')
    (htarget : m'.regs.get? .nextPC = some target) :
    (retireScalar bytes i).run m = .ok true (setPC m' target) := by
  simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc, hexpand, hrun,
    run_pure, run_tick_pc _ _ htarget]

/-- The instruction's Sail action cannot request a further AST expansion. -/
def NoRedirect (m : RegisterMachine) (i : instruction) : Prop :=
  ∀ more out, (executeSupported i).run m ≠ .ok (.ExecuteAs more) out

theorem noRedirect_of_success {m out : RegisterMachine} {i : instruction}
    (run : (executeSupported i).run m = .ok (.Retire_Success ()) out) : NoRedirect m i := by
  intro more target again
  rw [run] at again
  cases again

/-- A compressed instruction has the same retirement as its expansion at the
original byte width when the expansion itself has no further redirection. -/
theorem retireScalar_of_expansion (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (i expanded : instruction)
    (redirect : (executeSupported i).run (setNextPC m (s.advance bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (s.advance bytes).pc))
    (terminal : NoRedirect (setNextPC m (s.advance bytes).pc) expanded) :
    (retireScalar bytes i).run m = (retireScalar bytes expanded).run m := by
  simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc, ← pc_advance,
    redirect]
  cases observed : (executeSupported expanded).run (setNextPC m (s.advance bytes).pc) with
  | ok result out =>
    have terminalResult (more : instruction) : result ≠ .ExecuteAs more := by
      intro same
      exact terminal more out (same ▸ observed)
    clear observed terminal
    cases result
    case ExecuteAs next => exact False.elim (terminalResult next rfl)
    all_goals rfl
  | error => rfl

private theorem zca_at_misa (m : RegisterMachine) (value : Addr)
    (hmisa : m.regs.get? .misa = some value)
    (hzca : _get_Misa_C value = 1#1) :
    (currentlyEnabled .Ext_Zca).run m = .ok true m := by
  have hc : (currentlyEnabled .Ext_C).run m = .ok true m := by
    rw [currentlyEnabled.eq_def]
    simp [run_readRegister m .misa value hmisa, hzca, hartSupports,
      LeanRV64D.Functions.xlen, LeanRV64D.Functions.not]
  rw [currentlyEnabled.eq_def]
  simp [hc, hartSupports]

private theorem lift_sail {α β : Type} (a : SailM α) :
    (monadLift a : SailME β α) = ExceptT.lift a := rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : RegisterMachine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

/-- Every even target is legal for instruction alignment when the C extension
is enabled via misa.C. The Sail write is to nextPC, with retirement separate. -/
theorem run_jump_to (m : RegisterMachine) (target misaValue : Addr)
    (haligned : Sail.BitVec.access target 0 = 0#1)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1) :
    (jump_to target).run m = .ok (.Retire_Success ()) (setNextPC m target) := by
  have hc := zca_at_misa m misaValue hmisa hzca
  simp only [jump_to, ext_control_check_pc, haligned, PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert, SailME.run,
    PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true, if_true,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, run_map,
    run_bind, run_pure, run_set_next_pc, hc, LeanRV64D.Functions.not, RETIRE_SUCCESS,
    Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]

/-- Branch predicates as used by the compact symbolic machine. -/
def branchTaken (op : bop) (a b : Addr) : Bool :=
  match op with
  | .BEQ => Branch.eq.taken a b
  | .BNE => Branch.ne.taken a b
  | .BLTU => Branch.ltu.taken a b
  | .BGEU => Branch.geu.taken a b
  | .BLT => decide (a.toInt < b.toInt)
  | .BGE => decide (b.toInt ≤ a.toInt)

theorem run_BTYPE (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (x y : Reg) (imm : BitVec 13) (op : bop) (misaValue : Addr)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1) :
    (execute_BTYPE imm (.Regidx y) (.Regidx x) op).run m =
      .ok (.Retire_Success ())
        (if branchTaken op (s.reg x) (s.reg y)
          then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m _ misaValue haligned hmisa hzca
  cases op <;>
    simp [execute_BTYPE, branchTaken, Branch.taken, run_readGpr _ _ h,
      zopz0zI_u, zopz0zKzJ_u, zopz0zI_s, zopz0zKzJ_s, BitVec.ult_eq_decide,
      Sail.BitVec.toNatInt, sign_extend, Sail.BitVec.signExtend, RETIRE_SUCCESS] <;>
    split <;> simp_all [run_readRegister _ .PC _ h.pc]

theorem run_JAL (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d : Reg) (imm : BitVec 21) (link misaValue : Addr)
    (hlink : m.regs.get? .nextPC = some link)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1) :
    (execute_JAL imm (.Regidx d)).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.pc + imm.signExtend 64)) d link) := by
  have hJump := run_jump_to m _ misaValue haligned hmisa hzca
  simp [execute_JAL, get_next_pc, sign_extend, Sail.BitVec.signExtend, run_readRegister _ .PC _ h.pc,
    run_readRegister _ .nextPC _ hlink, hJump, run_writeGpr]

/-- The machine-mode profile disables landing-pad checks through mseccfg.MLPE. -/
theorem zicfilp_disabled_in_machine (m : RegisterMachine)
    (hpriv : m.regs.get? .cur_privilege = some .Machine)
    (hcfg : m.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m := by
  have hcsr : (currentlyEnabled .Ext_Zicsr).run m = .ok true m := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports]
  have hlpe : (get_xLPE .Machine).run m = .ok false m := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_readRegister m .mseccfg 0 hcfg, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hcsr, hlpe, run_readRegister m .cur_privilege .Machine hpriv, hartSupports]

theorem run_JALR (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (imm : BitVec 12) (link misaValue : Addr)
    (hlink : m.regs.get? .nextPC = some link)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1)
    (hcf : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    let target := (s.reg x + imm.signExtend 64) &&& ~~~(1 : Addr)
    (execute_JALR imm (.Regidx x) (.Regidx d)).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m target) d link) := by
  have hMask (a : Addr) : Sail.BitVec.update a 0 0#1 = a &&& ~~~(1 : Addr) := by
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.and_comm]
  have hAligned (a : Addr) : Sail.BitVec.access (a &&& ~~~(1 : Addr)) 0 = 0#1 := by
    change BitVec.ofBool ((a &&& ~~~(1 : Addr)).getLsbD 0) = 0#1
    simp
  have hJump := run_jump_to m _ misaValue (hAligned (s.reg x + imm.signExtend 64)) hmisa hzca
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by
    simp [update_elp_state, hcf]
  simp only [execute_JALR, run_bind, run_pure, hElp, get_next_pc, sign_extend,
    Sail.BitVec.signExtend, run_readGpr _ _ h, run_readRegister _ .nextPC _ hlink, hMask,
    hJump, run_writeGpr]

end Crypto.RISCV64.SailPort
