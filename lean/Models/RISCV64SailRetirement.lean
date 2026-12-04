import Models.RISCV64SailHart
import Models.RISCV64SailRegisters

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

/-- Platform conditions observed before a scalar instruction enters execution. -/
structure ActiveHart (s : Machine) : Prop where
  privilege : s.regs.get? .cur_privilege = some .Machine
  uninterrupted : (dispatchInterrupt .Machine).run s = .ok none s
  noLandingPad : s.regs.get? .elp = some 0#1

/-- The two forms of successful instruction dispatch supported by Sail. -/
inductive Executes (s : Machine) (i : instruction) (t : Machine) : Prop where
  | direct (exec : (executeSupported i).run s = .ok (.Retire_Success ()) t)
  | expanded (next : instruction) (middle : Machine)
      (expand : (executeSupported i).run s = .ok (.ExecuteAs next) middle)
      (exec : (executeSupported next).run middle = .ok (.Retire_Success ()) t)

theorem active_compressed (s t : Machine) (pc : Addr) (tick : Nat) (w : BitVec 16)
    (i : instruction) (hart : ActiveHart s) (regPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_RVC w) s)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (decoded : (encdec_compressed_backwards w).run s = .ok i s)
    (exec : Executes (setNextPC s (pc + 2#64)) i t) :
    (activeScalar tick).run s = .ok (.Step_Execute (.Retire_Success (), w.zeroExtend 32)) t := by
  have priv := run_readRegister _ _ _ hart.privilege
  have lp := run_readRegister _ _ _ hart.noLandingPad
  have pcRead := run_readRegister _ _ _ regPC
  have clearLP : (is_landing_pad_expected ()).run s = .ok false s := by
    simp only [is_landing_pad_expected, run_bind, run_map, lp, run_pure]
    rfl
  have pending := hart.uninterrupted
  have fallthrough : (LeanRV64D.writeReg .nextPC (Sail.BitVec.addInt pc 2)).run s =
      .ok () (setNextPC s (pc + 2#64)) := rfl
  simp only [EStateM.run] at priv clearLP pcRead pending fallthrough fetched enabled decoded
  cases exec with
  | direct exec =>
    simp only [EStateM.run] at exec
    simp [activeScalar, activeWith, SailME.run, PreSailME.run, ExceptT.run,
      ExceptT.mk, ExceptT.bind, ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map,
      EStateM.run, bind, EStateM.bind, pure, EStateM.pure, get_config_print_instr,
      ext_fetch_hook, ext_decode_compressed, pending, priv, clearLP, pcRead, fallthrough,
      fetched, enabled, decoded, exec, zero_extend, Sail.BitVec.zeroExtend]
  | expanded next middle expand exec =>
    simp only [EStateM.run] at expand exec
    simp [activeScalar, activeWith, SailME.run, PreSailME.run, ExceptT.run,
      ExceptT.mk, ExceptT.bind, ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map,
      EStateM.run, bind, EStateM.bind, pure, EStateM.pure, get_config_print_instr,
      ext_fetch_hook, ext_decode_compressed, pending, priv, clearLP, pcRead, fallthrough,
      fetched, enabled, decoded, expand, exec, zero_extend, Sail.BitVec.zeroExtend]

theorem active_base (s t : Machine) (pc : Addr) (tick : Nat) (w : BitVec 32)
    (i : instruction) (hart : ActiveHart s) (regPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base w) s)
    (decoded : (encdec_backwards w).run s = .ok i s)
    (exec : Executes (setNextPC s (pc + 4#64)) i t) :
    (activeScalar tick).run s = .ok (.Step_Execute (.Retire_Success (), w)) t := by
  have priv := run_readRegister _ _ _ hart.privilege
  have lp := run_readRegister _ _ _ hart.noLandingPad
  have pcRead := run_readRegister _ _ _ regPC
  have clearLP : (is_landing_pad_expected ()).run s = .ok false s := by
    simp only [is_landing_pad_expected, run_bind, run_map, lp, run_pure]
    rfl
  have pending := hart.uninterrupted
  have fallthrough : (LeanRV64D.writeReg .nextPC (Sail.BitVec.addInt pc 4)).run s =
      .ok () (setNextPC s (pc + 4#64)) := rfl
  simp only [EStateM.run] at priv clearLP pcRead pending fallthrough fetched decoded
  cases exec with
  | direct exec =>
    simp only [EStateM.run] at exec
    simp [activeScalar, activeWith, SailME.run, PreSailME.run, ExceptT.run,
      ExceptT.mk, ExceptT.bind, ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map,
      EStateM.run, bind, EStateM.bind, pure, EStateM.pure, get_config_print_instr,
      ext_fetch_hook, ext_decode, pending, priv, clearLP, pcRead, fallthrough,
      fetched, decoded, exec, zero_extend, Sail.BitVec.zeroExtend]
  | expanded next middle expand exec =>
    simp only [EStateM.run] at expand exec
    simp [activeScalar, activeWith, SailME.run, PreSailME.run, ExceptT.run,
      ExceptT.mk, ExceptT.bind, ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map,
      EStateM.run, bind, EStateM.bind, pure, EStateM.pure, get_config_print_instr,
      ext_fetch_hook, ext_decode, pending, priv, clearLP, pcRead, fallthrough,
      fetched, decoded, expand, exec, zero_extend, Sail.BitVec.zeroExtend]

/-- A single update to one of Sail's typed registers. -/
def writeCSR (s : Machine) (r : Register) (v : RegisterType r) : Machine :=
  { s with regs := s.regs.insert r v }

theorem run_writeCSR (s : Machine) (r : Register) (v : RegisterType r) :
    (LeanRV64D.writeReg r v).run s = .ok () (writeCSR s r v) := rfl

/-- Commit a successfully executed instruction on an active hart with its
instruction-retired counter inhibited. The counter-enable flag is still written. -/
theorem hartStep_retired_inhibited (s t : Machine) (tick : Nat) (wait : Bool)
    (pc : Addr) (bits : BitVec 32)
    (priv : s.regs.get? .cur_privilege = some .Machine)
    (inhibit : (should_inc_minstret .Machine).run s = .ok false s)
    (awake : (writeCSR s .minstret_increment false).regs.get? .hart_state = some (.HART_ACTIVE ()))
    (exec : (activeScalar tick).run (writeCSR s .minstret_increment false) =
      .ok (.Step_Execute (.Retire_Success (), bits)) t)
    (active : t.regs.get? .hart_state = some (.HART_ACTIVE ()))
    (next : t.regs.get? .nextPC = some pc)
    (flag : (setPC t pc).regs.get? .minstret_increment = some false) :
    (hartStep tick wait).run s = .ok false (setPC t pc) := by
  have cur := run_readRegister _ _ _ priv
  have start := run_readRegister _ _ _ awake
  have act := run_readRegister _ _ _ active
  have commit := run_tick_pc t pc next
  have count := run_readRegister _ _ _ flag
  have set := run_writeCSR s .minstret_increment false
  simp only [EStateM.run] at cur start act commit count set inhibit exec
  simp [hartStep, stepWith, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    cur, inhibit, set, start, exec, act, commit, count, andM, orM, toBool, PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert, hart_is_active,
    get_config_rvfi]

end Crypto.RISCV64.SailPort
