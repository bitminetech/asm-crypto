import LeanRV64D.InstsEnd
import Models.RISCV64Sail
import Models.RISCV64SailMemoryPlatform
import Models.RISCV64SailRegisters

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev RAMState := SequentialState RegisterType trivialChoiceSource

/-- These conditions let Sail take the unsplit path through a data access.
    Pointer masking and access geometry are checked separately from RAM. -/
structure ScalarDataRAM (s : RAMState) (a : Addr) (n : Nat) : Prop where
  noPointerMask : s.regs.get? Register.mseccfg = some 0
  aligned : is_aligned_vaddr (.Virtaddr a) n = true
  singlePage : (split_on_page_boundary a n).run s = .ok (↑n, 0) s

private theorem bare_translation_mode :
    (Privilege.Machine == .Machine) = true := rfl

private theorem same_bare : (SATPMode.Bare != .Bare) = false := rfl
private theorem eq_bare : (SATPMode.Bare == .Bare) = true := rfl

/-- Expands the state and error monads in the generated Sail terms. -/
local macro "simpState" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [$args,*, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, translationMode, Functions.not, bare_translation_mode, same_bare, eq_bare])

theorem transformDataAddress_bare (s : RAMState) (a : Addr)
    (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data)
    (bare : BareMachine s) (mask : s.regs.get? Register.mseccfg = some 0) :
    (transform_effective_address (.Virtaddr a) access).run s = .ok (.Virtaddr a) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have loadGuard0 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have loadGuard1 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have loadGuard2 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  have storeGuard0 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have storeGuard1 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have storeGuard2 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  rcases scalar with rfl | rfl <;>
    simpState [transform_effective_address, hStatus, hMprv, hPriv, get_pmlen,
      is_pmm_applicable, get_pmm, mask, _get_Seccfg_PMM, pmm_mode_backwards,
      pm_transform_PA, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
      zero_extend, Sail.BitVec.zeroExtend,
      loadGuard0, loadGuard1, loadGuard2, storeGuard0, storeGuard1, storeGuard2]

private theorem translate_and_read_RAM (m : Memory) (s : RAMState) (a : Addr) (n : Nat)
    (positive : 0 < n) (bare : BareMachine s) (ram : PhysicalRAM s a n (.Load .Data))
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees m s) (allowed : m.canRead a n = true) :
    (translate_and_read_value (.Virtaddr a) n (.Load .Data) false false false).run s =
      .ok (.Ok (.Physaddr a, readValue m a n)) s := by
  have addr := translateAddr_bare s a (.Load .Data) (Or.inl rfl) bare
  have read := mem_read_RAM m s a n (.Load .Data) positive bare ram ordinary agree
    (mapped_of_read m a n allowed)
  simp only [EStateM.run] at addr read
  simp [translate_and_read_value, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    addr, read]

private theorem fullWidth (n : Nat) (positive : 0 < n) :
    (8 * (n : Int) - 1).toNat - 0 + 1 = 8 * n := by omega

theorem vmem_read_addr_RAM (m : Memory) (s : RAMState) (a : Addr) (n : Nat)
    (positive : 0 < n) (bare : BareMachine s) (dataRAM : ScalarDataRAM s a n)
    (ram : PhysicalRAM s a n (.Load .Data))
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees m s) (allowed : m.canRead a n = true) :
    (vmem_read_addr (.Virtaddr a) n (.Load .Data) false false false).run s =
      .ok (.Ok (readValue m a n)) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have page := dataRAM.singlePage
  have alignment := dataRAM.aligned
  have read := translate_and_read_RAM m s a n positive bare ram ordinary agree allowed
  simp only [EStateM.run] at page read
  simpState [vmem_read_addr, hStatus, hMprv, hPriv, page, alignment, read,
    sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]
  rw [show (8 * (n : Int) - 1).toNat + 1 = 8 * n by omega]
  simp

private theorem storeSlice (n : Nat) (v : BitVec (8 * n)) (positive : 0 < n) :
    (Sail.BitVec.extractLsb v (8 * (n : Int) - 1).toNat 0).setWidth (8 * n) = v := by
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]
  rw [fullWidth n positive]
  simp

theorem vmem_write_addr_RAM (s : RAMState) (a : Addr) (n : Nat) (v : BitVec (8 * n))
    (positive : 0 < n) (bare : BareMachine s) (dataRAM : ScalarDataRAM s a n)
    (ram : PhysicalRAM s a n (.Store .Data))
    (ordinary : (within_mmio_writable (.Physaddr a) n).run s = .ok false s) :
    (vmem_write_addr (.Virtaddr a) n v (.Store .Data) false false false).run s =
      .ok (.Ok true) (putByteList s (storeBytes a v)) := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have page := dataRAM.singlePage
  have alignment := dataRAM.aligned
  have addr := translateAddr_bare s a (.Store .Data) (Or.inr (Or.inl rfl)) bare
  have ea := mem_write_ea_RAM s a n bare ram
  have write := mem_write_value_RAM s a n v positive bare ram ordinary
  simp only [EStateM.run] at page addr ea write
  simpState [vmem_write_addr, hStatus, hMprv, hPriv, page, alignment, addr, ea, write,
    sys_misaligned_order_decreasing, bits_of_virtaddr, is_store_conditional,
    PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert, storeSlice n v positive]

private theorem transformedGprAddress (m : RAMState) (s : CPU) (base : Reg)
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

private theorem width_positive (w : Width) : 0 < w.bytes := by cases w <;> decide

private theorem extend_readValue (m : Memory) (a : Addr) (w : Width) :
    extend_value (w == .byte) (readValue m a w.bytes) = w.load m a := by
  cases w <;> simp [Width.load, Width.bytes, extend_value, readValue_one, readValue_four,
    readValue_eight, zero_extend, sign_extend, Sail.BitVec.zeroExtend, Sail.BitVec.signExtend]

private theorem execute_LOAD_RAM_extend (m : RAMState) (s : CPU) (base dst : Reg) (imm : BitVec 12)
    (w : Width) (unsigned : Bool) (bare : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees s.mem m) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a w.bytes → PhysicalRAM m a w.bytes (.Load .Data) →
    (within_mmio_readable (.Physaddr a) w.bytes).run m = .ok false m →
    s.mem.canRead a w.bytes = true →
    (execute_LOAD imm (.Regidx base) (.Regidx dst) unsigned w.bytes).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (extend_value unsigned (readValue s.mem a w.bytes))) := by
  intro a dataRAM ram ordinary allowed
  have adr := transformedGprAddress m s base (imm.signExtend 64) w.bytes (.Load .Data)
    (Or.inl rfl) bare dataRAM.noPointerMask regs
  have val := vmem_read_addr_RAM s.mem m a w.bytes (width_positive w)
    bare dataRAM ram ordinary agree allowed
  have read :
      (vmem_read (.Regidx base) (imm.signExtend 64) w.bytes (.Load .Data) false false false).run m =
        .ok (.Ok (readValue s.mem a w.bytes)) m := by
    simp only [EStateM.run, a] at adr val
    simpState [vmem_read, adr, val]
    rfl
  have wr := run_writeGpr m dst (extend_value unsigned (readValue s.mem a w.bytes))
  simp only [EStateM.run] at read wr
  have widthCheck : w.bytes ≤ Functions.xlen_bytes := by cases w <;> decide
  simp [execute_LOAD, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert, widthCheck, sign_extend, Sail.BitVec.signExtend, read, wr,
    RETIRE_SUCCESS]

theorem execute_LOAD_RAM (m : RAMState) (s : CPU) (base dst : Reg) (imm : BitVec 12)
    (w : Width) (bare : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees s.mem m) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a w.bytes → PhysicalRAM m a w.bytes (.Load .Data) →
    (within_mmio_readable (.Physaddr a) w.bytes).run m = .ok false m →
    s.mem.canRead a w.bytes = true →
    (execute_LOAD imm (.Regidx base) (.Regidx dst) (w == .byte) w.bytes).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (w.load s.mem a)) := by
  simpa only [extend_readValue] using
    execute_LOAD_RAM_extend m s base dst imm w (w == .byte) bare regs agree

/-- The RV64 LWU instruction zero-extends the loaded 32-bit word. -/
theorem execute_LWU_RAM (m : RAMState) (s : CPU) (base dst : Reg) (imm : BitVec 12)
    (bare : BareMachine m) (regs : RegistersAgree m s) (agree : RAMAgrees s.mem m) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a 4 → PhysicalRAM m a 4 (.Load .Data) →
    (within_mmio_readable (.Physaddr a) 4).run m = .ok false m →
    s.mem.canRead a 4 = true →
    (execute_LOAD imm (.Regidx base) (.Regidx dst) true 4).run m =
      .ok (.Retire_Success ()) (writeGpr m dst ((s.mem.read32 a).zeroExtend 64)) := by
  simpa [Width.bytes, readValue_four, extend_value, zero_extend, Sail.BitVec.zeroExtend] using
    execute_LOAD_RAM_extend m s base dst imm .word true bare regs agree

private theorem writeByteList_storeWidth (m : Memory) (a : Addr) (v : Addr) (w : Width) :
    writeByteList m (storeBytes (n := w.bytes) a (v.setWidth (8 * w.bytes))) = w.store m a v := by
  cases w <;> simp [Width.store, Width.bytes, writeByteList_store_one,
    writeByteList_store_four, writeByteList_store_eight]

private theorem extractWord (v : Addr) (w : Width) :
    (Sail.BitVec.extractLsb v (((w.bytes : Int) * 8) - 1).toNat 0).setWidth (8 * w.bytes) =
      v.setWidth (8 * w.bytes) := by
  cases w <;> simp [Width.bytes, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.setWidth_eq_extractLsb']

theorem execute_STORE_RAM (m : RAMState) (s : CPU) (base src : Reg) (imm : BitVec 12)
    (w : Width) (bare : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees s.mem m) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a w.bytes → PhysicalRAM m a w.bytes (.Store .Data) →
    (within_mmio_writable (.Physaddr a) w.bytes).run m = .ok false m →
    ∃ m', (execute_STORE imm (.Regidx src) (.Regidx base) w.bytes).run m =
      .ok (.Retire_Success ()) m' ∧ m'.regs = m.regs ∧ RAMAgrees (w.store s.mem a (s.reg src)) m' := by
  intro a dataRAM ram ordinary
  let v := (s.reg src).setWidth (8 * w.bytes)
  have adr := transformedGprAddress m s base (imm.signExtend 64) w.bytes (.Store .Data)
    (Or.inr rfl) bare dataRAM.noPointerMask regs
  have val := vmem_write_addr_RAM m a w.bytes v (width_positive w)
    bare dataRAM ram ordinary
  have write :
      (vmem_write (.Regidx base) (imm.signExtend 64) w.bytes v (.Store .Data) false false false).run m =
        .ok (.Ok true) (putByteList m (storeBytes a v)) := by
    simp only [EStateM.run, a] at adr val
    simpState [vmem_write, adr, val]
    rfl
  refine ⟨putByteList m (storeBytes a v), ?_, putByteList_regs _ _, ?_⟩
  · have rd := run_readGpr m s regs src
    have widthCheck : w.bytes ≤ Functions.xlen_bytes := by cases w <;> decide
    simp [execute_STORE, run_bind, run_pure, run_map, SailME.run, PreSail.PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert, widthCheck, sign_extend, Sail.BitVec.signExtend, rd, write,
      extractWord (s.reg src) w, v, RETIRE_SUCCESS]
  · rw [← writeByteList_storeWidth]
    exact storeBytes_agrees s.mem m a w.bytes v agree ram.inRange

#print axioms execute_LOAD_RAM
#print axioms execute_LWU_RAM
#print axioms execute_STORE_RAM

end Crypto.RISCV64.SailPort
