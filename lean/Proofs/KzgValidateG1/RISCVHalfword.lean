import Proofs.RISCV64.SailExtensions

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev RAMState := SequentialState RegisterType trivialChoiceSource

local macro "simpState" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [$args,*, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, translationMode, Functions.not])

private theorem halfDataAddress (m : RAMState) (s : CPU) (base : Reg)
    (offset : Addr) (n : Nat) (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data)
    (bare : BareMachine m) (mask : m.regs.get? Register.mseccfg = some 0)
    (regs : RegistersAgree m s) :
    (get_transformed_data_addr (.Regidx base) offset access n).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr (s.reg base + offset))) m := by
  have read := run_readGpr m s regs base
  have addr := transformDataAddress_bare m (s.reg base + offset) access scalar bare mask
  simp only [EStateM.run] at read addr
  simp [get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, read, addr]

private theorem execute_LHU_raw (m : RAMState) (s : CPU) (base dst : Reg) (imm : BitVec 12)
    (bare : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees s.mem m) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a 2 → PhysicalRAM m a 2 (.Load .Data) →
    (within_mmio_readable (.Physaddr a) 2).run m = .ok false m →
    s.mem.canRead a 2 = true →
    (execute_LOAD imm (.Regidx base) (.Regidx dst) true 2).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (extend_value true (readValue s.mem a 2))) := by
  intro a dataRAM ram ordinary allowed
  have adr := halfDataAddress m s base (imm.signExtend 64) 2 (.Load .Data)
    (Or.inl rfl) bare dataRAM.noPointerMask regs
  have val := vmem_read_addr_RAM s.mem m a 2 (by decide)
    bare dataRAM ram ordinary agree allowed
  have read :
      (vmem_read (.Regidx base) (imm.signExtend 64) 2 (.Load .Data) false false false).run m =
        .ok (.Ok (readValue s.mem a 2)) m := by
    simp only [EStateM.run, a] at adr val
    simpState [vmem_read, adr, val]
    rfl
  have wr := run_writeGpr m dst (extend_value true (readValue s.mem a 2))
  simp only [EStateM.run] at read wr
  have widthCheck : 2 ≤ Functions.xlen_bytes := by decide
  simp [execute_LOAD, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.assert, widthCheck, sign_extend, Sail.BitVec.signExtend, read, wr,
    RETIRE_SUCCESS]

theorem execute_LHU_RAM (m : RAMState) (s : CPU) (base dst : Reg) (imm : BitVec 12)
    (bare : BareMachine m) (regs : RegistersAgree m s) (agree : RAMAgrees s.mem m) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a 2 → PhysicalRAM m a 2 (.Load .Data) →
    (within_mmio_readable (.Physaddr a) 2).run m = .ok false m →
    s.mem.canRead a 2 = true →
    (execute_LOAD imm (.Regidx base) (.Regidx dst) true 2).run m =
      .ok (.Retire_Success ()) (writeGpr m dst ((s.mem.read16 a).zeroExtend 64)) := by
  intro a geometry physical ordinary allowed
  have effect := execute_LHU_raw m s base dst imm bare regs agree geometry physical ordinary allowed
  rw [readValue_two] at effect
  exact effect

theorem lhu_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (d base : Reg) (imm : BitVec 12) :
    let next := setNextPC m (s.advance 4).pc
    let a := s.reg base + imm.signExtend 64
    BareMachine next → ScalarDataRAM next a 2 → PhysicalRAM next a 2 (.Load .Data) →
    (within_mmio_readable (.Physaddr a) 2).run next = .ok false next →
    s.mem.canRead a 2 = true →
    RetiresTo m 4 (.LOAD (imm, .Regidx base, .Regidx d, true, 2))
      ((s.advance 4).put d ((s.mem.read16 a).zeroExtend 64)) := by
  intro next a bare geometry physical ordinary allowed
  have ram := view.ram.of_mem_eq (after := next) rfl
  have effect := execute_LHU_RAM next s base d imm bare (view.regs.next _) ram
    geometry physical ordinary allowed
  exact retireGpr_to m s view 4 _ d _ effect

#print axioms lhu_retires

end Crypto.RISCV64.SailPort
