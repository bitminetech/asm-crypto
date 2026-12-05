import Proofs.BlsFp12Frobenius.RISCVCode
import Proofs.RISCV64.SailExtensions

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

local macro "simpSail" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [$args,*, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get])

private theorem load_address (m : Machine) (s : CPU) (base : Reg) (offset : Addr)
    (bare : BareMachine m) (mask : m.regs.get? Register.mseccfg = some 0)
    (regs : RegistersAgree m s) :
    (get_transformed_data_addr (.Regidx base) offset (.Load .Data) 2).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr (s.reg base + offset))) m := by
  have read := run_readGpr m s regs base
  have addr := transformDataAddress_bare m (s.reg base + offset) (.Load .Data) (Or.inl rfl) bare mask
  simp only [EStateM.run] at read addr
  simp [get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, read, addr]

private theorem lhu_reads_ram (m : Machine) (s : CPU) (src dst : Reg) (imm : BitVec 12)
    (bare : BareMachine m) (regs : RegistersAgree m s) (agree : RAMAgrees s.mem m) :
    let address := s.reg src + imm.signExtend 64
    ScalarDataRAM m address 2 → PhysicalRAM m address 2 (.Load .Data) →
    (within_mmio_readable (.Physaddr address) 2).run m = .ok false m →
    s.mem.canRead address 2 = true →
    (execute_LOAD imm (.Regidx src) (.Regidx dst) true 2).run m =
      .ok (.Retire_Success ()) (writeGpr m dst ((s.mem.read16 address).zeroExtend 64)) := by
  intro address geometry ram ordinary allowed
  have adr := load_address m s src (imm.signExtend 64) bare geometry.noPointerMask regs
  have val := vmem_read_addr_RAM s.mem m address 2 (by decide) bare geometry ram ordinary agree allowed
  have read :
      (vmem_read (.Regidx src) (imm.signExtend 64) 2 (.Load .Data) false false false).run m =
        .ok (.Ok (readValue s.mem address 2)) m := by
    simp only [EStateM.run, address] at adr val
    simpSail [vmem_read, adr, val]
    rfl
  have write := run_writeGpr m dst (extend_value true (readValue s.mem address 2))
  simp only [EStateM.run] at read
  simp [EStateM.run, extend_value, readValue_two, zero_extend, Sail.BitVec.zeroExtend] at write
  have widthCheck : 2 ≤ Functions.xlen_bytes := by decide
  simp [execute_LOAD, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.assert, widthCheck, sign_extend, Sail.BitVec.signExtend, read, write,
    RETIRE_SUCCESS, extend_value, readValue_two, zero_extend, Sail.BitVec.zeroExtend]

theorem lhu_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (dst src : Reg) (imm : BitVec 12) :
    let next := setNextPC m (s.advance 4).pc
    let address := s.reg src + imm.signExtend 64
    BareMachine next → ScalarDataRAM next address 2 → PhysicalRAM next address 2 (.Load .Data) →
    (within_mmio_readable (.Physaddr address) 2).run next = .ok false next →
    s.mem.canRead address 2 = true →
    RetiresTo m 4 (.LOAD (imm, .Regidx src, .Regidx dst, true, 2))
      ((Op.unsignedHalfword dst src imm).step s) := by
  intro next address bare geometry physical ordinary allowed
  have ram := view.ram.of_mem_eq (after := next) rfl
  have effect := lhu_reads_ram next s src dst imm bare (view.regs.next _) ram
    geometry physical ordinary allowed
  exact retireGpr_to m s view 4 _ dst _ effect

end Crypto.BlsFp12Frobenius.RISCV64
