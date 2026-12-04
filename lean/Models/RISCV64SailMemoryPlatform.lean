import LeanRV64D.Fetch
import Models.RISCV64SailMemory

namespace Crypto.RISCV64.SailPort

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev RAMState := SequentialState RegisterType trivialChoiceSource

/-- Control registers for identity translation in a machine-mode call. -/
structure BareMachine (s : RAMState) : Prop where
  privilege : s.regs.get? Register.cur_privilege = some .Machine
  status : ∃ status : BitVec 64, s.regs.get? Register.mstatus = some status ∧
    _get_Mstatus_MPRV status = 0

/-- Attributes of an ordinary physical RAM access on this Sail machine.
    These are the upstream checks that precede any byte-memory operation. -/
structure PhysicalRAM (s : RAMState) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop where
  inRange : a.toNat + n ≤ 2 ^ 64
  attributes : (pmaCheck (.Physaddr a) n access .PBMT_PMA false).run s =
    .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s
  protection : (pmpCheck (.Physaddr a) n access .Machine).run s = .ok none s

theorem physicalRAM_pma (s : RAMState) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (ram : PhysicalRAM s a n access) :
    (check_pma_with_pmp_priority access .PBMT_PMA .Machine (.Physaddr a) n false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  have attrs := ram.attributes
  simp only [EStateM.run] at attrs
  simp [check_pma_with_pmp_priority, EStateM.run, bind, EStateM.bind, pure,
    EStateM.pure, attrs]

theorem translateAddr_bare (s : RAMState) (a : Addr)
    (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ())
    (bare : BareMachine s) :
    (translateAddr (.Virtaddr a) access).run s = .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  rcases scalar with rfl | rfl | rfl <;>
    simp [translateAddr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, hStatus, hPriv, effectivePrivilege, hMprv, translationMode,
      is_shadow_stack_access, bits_of_virtaddr, init_ext_ptw,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl, zero_extend, Sail.BitVec.zeroExtend]

private theorem addInt_zero (a : Addr) : Sail.BitVec.addInt a 0 = a := by
  change a + (0 : Addr) = a
  exact BitVec.add_zero a

theorem checked_mem_read_RAM (m : Memory) (s : RAMState) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (positive : 0 < n)
    (ram : PhysicalRAM s a n access)
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees m s) (mapped : m.allPerm (·.isSome) a n = true) :
    (checked_mem_read access .PBMT_PMA .Machine (.Physaddr a) n false false false false).run s =
      .ok (.Ok (readValue m a n, ())) s := by
  have pma := physicalRAM_pma s a n access ram
  have pmp := ram.protection
  have rd := read_ram_plain m s a n agree ram.inRange mapped
  simp only [EStateM.run] at pma pmp ordinary rd
  simp [checked_mem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, ordinary, rd, Functions.split_misaligned,
    Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
    read_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
    default_meta]
  have fullWidth : (8 * (n : Int)).toNat = 8 * n := by omega
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', fullWidth, zeros,
    BitVec.zeroExtend]
  have sliceWidth : (8 * (n : Int) - 1).toNat - (0 * (n : Int)).toNat + 1 = 8 * n :=
    by omega
  rw [sliceWidth]
  simp

theorem mem_read_RAM (m : Memory) (s : RAMState) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (positive : 0 < n)
    (bare : BareMachine s) (ram : PhysicalRAM s a n access)
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees m s) (mapped : m.allPerm (·.isSome) a n = true) :
    (mem_read access .PBMT_PMA (.Physaddr a) n false false false).run s =
      .ok (.Ok (readValue m a n)) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have read := checked_mem_read_RAM m s a n access positive ram ordinary agree mapped
  simp only [EStateM.run] at read
  simp [mem_read, mem_read_priv, mem_read_priv_meta, MemoryOpResult_drop_meta,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    hStatus, hMprv, hPriv, read]

theorem fetchBytes_RAM (m : Memory) (s : RAMState) (start a : Addr) (n : Nat)
    (positive : 0 < n) (bare : BareMachine s)
    (ram : PhysicalRAM s a n (.InstructionFetch ()))
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees m s) (executable : m.canExec a n = true) :
    (fetch_bytes start a n).run s = .ok (.FetchBytes_Success (readValue m a n)) s := by
  have addr := translateAddr_bare s a (.InstructionFetch ()) (Or.inr (Or.inr rfl)) bare
  have read := mem_read_RAM m s a n (.InstructionFetch ()) positive bare ram ordinary agree
    (mapped_of_exec m a n executable)
  simp only [EStateM.run] at addr read
  simp [fetch_bytes, ext_fetch_check_pc, SailME.run, PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, read]

private theorem extractForStore (n : Nat) (v : BitVec (8 * n)) (hn : 0 < n) :
    (Sail.BitVec.extractLsb v (8 * (n : Int) - 1).toNat (0 * (n : Int)).toNat).setWidth (8 * n) =
      v := by
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  have sliceWidth : (8 * (n : Int) - 1).toNat - (0 * (n : Int)).toNat + 1 = 8 * n :=
    by omega
  rw [sliceWidth]
  simp

theorem checked_mem_write_RAM (s : RAMState) (a : Addr) (n : Nat) (v : BitVec (8 * n))
    (positive : 0 < n) (ram : PhysicalRAM s a n (.Store .Data))
    (ordinary : (within_mmio_writable (.Physaddr a) n).run s = .ok false s) :
    (checked_mem_write (.Physaddr a) n v (.Store .Data) .PBMT_PMA .Machine () false false false).run s =
      .ok (.Ok true) (putByteList s (storeBytes a v)) := by
  have pma := physicalRAM_pma s a n (.Store .Data) ram
  have pmp := ram.protection
  have wr := write_ram_plain s a n v
  simp only [EStateM.run] at pma pmp ordinary wr
  simp [checked_mem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, ordinary, Functions.split_misaligned,
    Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
    write_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
    extractForStore n v positive, wr]

theorem mem_write_value_RAM (s : RAMState) (a : Addr) (n : Nat) (v : BitVec (8 * n))
    (positive : 0 < n) (bare : BareMachine s) (ram : PhysicalRAM s a n (.Store .Data))
    (ordinary : (within_mmio_writable (.Physaddr a) n).run s = .ok false s) :
    (mem_write_value (.Physaddr a) n v (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (putByteList s (storeBytes a v)) := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have write := checked_mem_write_RAM s a n v positive ram ordinary
  simp only [EStateM.run] at write
  simp [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, default_meta,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    hStatus, hMprv, hPriv, write]

theorem mem_write_ea_RAM (s : RAMState) (a : Addr) (n : Nat) (bare : BareMachine s)
    (ram : PhysicalRAM s a n (.Store .Data)) :
    (mem_write_ea (.Physaddr a) n (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok ()) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have pma := physicalRAM_pma s a n (.Store .Data) ram
  have pmp := ram.protection
  simp only [EStateM.run] at pma pmp
  simp [mem_write_ea, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, Functions.split_misaligned, Functions.bits_of_physaddr,
    Functions.misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags,
    untilFuelM, untilFuelM.go, PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl, write_ram_ea,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, hStatus, hMprv, hPriv]

#print axioms translateAddr_bare
#print axioms fetchBytes_RAM
#print axioms mem_write_value_RAM
#print axioms mem_write_ea_RAM

end Crypto.RISCV64.SailPort
