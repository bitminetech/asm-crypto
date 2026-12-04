import Models.RISCV64SailMemoryPlatform
import Models.RISCV64SailRegisters

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev RAMState := SequentialState RegisterType trivialChoiceSource

/-- The pinned Sail model has CLINT and signature MMIO regions. The caller
    chooses data and code placement outside these devices. HTIF can be disabled
    by storing `none` in its address register. -/
theorem ordinary_mmio (s : RAMState) (a : Addr) (n : Nat)
    (htif : s.regs.get? Register.htif_tohost_base = some none)
    (noCLINT : ¬ (0x02000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x020c0000))
    (noSig : ¬ (0x0c000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x0c000020)) :
    (within_mmio_readable (.Physaddr a) n).run s = .ok false s ∧
    (within_mmio_writable (.Physaddr a) n).run s = .ok false s := by
  have b1 : BitVec.toNat plat_clint_base = 33554432 := rfl
  have s1 : BitVec.toNat plat_clint_size = 786432 := rfl
  have b2 : BitVec.toNat plat_sig_base = 201326592 := rfl
  have s2 : BitVec.toNat plat_sig_size = 32 := rfl
  have hcl : (decide (33554432 ≤ BitVec.toNat a) &&
      decide ((BitVec.toNat a : Int) + (n : Int) ≤ 34340864)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have hsig : (decide (201326592 ≤ BitVec.toNat a) &&
      decide ((BitVec.toNat a : Int) + (n : Int) ≤ 201326624)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  constructor <;>
  · simp [within_mmio_readable, within_mmio_writable, within_clint, within_sig,
      within_htif_readable, within_htif_writable, get_config_rvfi, plat_have_clint,
      plat_have_sig, Functions.not, run_bind, run_pure, run_map, run_andM, run_orM,
      run_readRegister s Register.htif_tohost_base none htif,
      Sail.BitVec.toNatInt, b1, s1, b2, s2]
    simp only [hcl, hsig]
    simp [run_readRegister s Register.htif_tohost_base none htif]

/-- A naturally aligned access that matches a permissive PMA region takes the
    nonsplit path through Sail's PMA checks. -/
theorem pma_aligned (s : RAMState) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (regions : List PMA_Region) (region : PMA_Region)
    (lookup : s.regs.get? Register.pma_regions = some regions)
    (matched : matching_pma_region regions (.Physaddr a) n = some region)
    (aligned : is_aligned_paddr (.Physaddr a) n = true)
    (allowed : (access = .Load .Data ∧ region.attributes.readable = true) ∨
      (access = .Store .Data ∧ region.attributes.writable = true) ∨
      (access = .InstructionFetch () ∧ region.attributes.executable = true)) :
    (pmaCheck (.Physaddr a) n access .PBMT_PMA false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  rcases allowed with ⟨rfl, right⟩ | ⟨rfl, right⟩ | ⟨rfl, right⟩ <;>
    simp [pmaCheck, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, lookup, matched, override_PMA, right, Functions.not,
      PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert, mag_pma_check, is_mag_applicable_access, aligned]

private theorem readRegister_run (s : RAMState) (r : Register) (v : RegisterType r)
    (h : s.regs.get? r = some v) :
    (LeanRV64D.readReg r).run s = .ok v s := by
  simp [PreSail.readReg, EStateM.run, bind, EStateM.bind, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, h]

private theorem pmpAddr_zero (s : RAMState) (i : Nat) (bound : i < 64)
    (cfg : s.regs.get? Register.pmpcfg_n = some (.replicate 64 0))
    (adrs : s.regs.get? Register.pmpaddr_n = some (.replicate 64 0)) :
    pmpReadAddrReg i s = .ok 0 s := by
  have cfgRead := readRegister_run s Register.pmpcfg_n _ cfg
  have adrRead := readRegister_run s Register.pmpaddr_n _ adrs
  simp only [EStateM.run] at cfgRead adrRead
  simp [pmpReadAddrReg, bind, EStateM.bind, pure, EStateM.pure, cfgRead, adrRead,
    sys_pmp_grain, GetElem?.getElem!, decidableGetElem?, bound]
  rfl

private theorem pmpMatch_off (p : physaddr) (n : BitVec 64) (addr prev : BitVec 64) :
    pmpMatchAddr p n 0#8 addr prev = pure .PMP_NoMatch := by
  cases p
  rfl

private theorem getReplicate {α : Type} {n : Nat} (v : α) (i : Fin n) :
    (Vector.replicate n v).get i = v := by
  exact Vector.getElem_replicate i.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- A machine-mode access passes PMP when all of the configured entries are off. -/
theorem pmp_disabled (s : RAMState) (a : Addr) (n : Nat) (access : MemoryAccessType mem_payload)
    (cfg : s.regs.get? Register.pmpcfg_n = some (.replicate 64 0))
    (adrs : s.regs.get? Register.pmpaddr_n = some (.replicate 64 0)) :
    (pmpCheck (.Physaddr a) n access .Machine).run s = .ok none s := by
  have cfgRead := readRegister_run s Register.pmpcfg_n _ cfg
  have addrRead (i : Nat) (h : i < 64) := pmpAddr_zero s i h cfg adrs
  simp only [EStateM.run] at cfgRead
  simp [pmpCheck, sys_pmp_count, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, ForIn.forIn, ForIn'.forIn', IntRange.forIn',
    IntRange.forIn'.loop, Membership.mem, cfgRead, addrRead, pmpMatch_off,
    getReplicate, GetElem?.getElem!, GetElem?.getElem?,
    decidableGetElem?, GetElem.getElem,
    show (Privilege.Machine == .Machine) = true from rfl]

/-- The immutable protection configuration for the scalar RAM examples. -/
def scalarRAMRegion : PMA_Region :=
  { base := 0x80000000
    size := 0x80000000
    include_in_device_tree := false
    attributes := { (default : PMA) with
      mem_type := .MainMemory
      executable := true
      readable := true
      writable := true
      read_idempotent := true
      write_idempotent := true } }

/-- Machine-mode register configuration and a RAM-only PMA window. -/
def scalarRAMState : RAMState :=
  let regs := (default : RAMState).regs
    |>.insert Register.cur_privilege .Machine
    |>.insert Register.mstatus 0
    |>.insert Register.mseccfg 0
    |>.insert Register.pmpcfg_n (.replicate 64 0)
    |>.insert Register.pmpaddr_n (.replicate 64 0)
    |>.insert Register.htif_tohost_base none
    |>.insert Register.pma_regions [scalarRAMRegion]
  { (default : RAMState) with regs }

private theorem scalarRAMState_status :
    scalarRAMState.regs.get? Register.mstatus = some 0 := by
  simp [scalarRAMState, Std.ExtDHashMap.get?_insert]

private theorem scalarRAMState_regions :
    scalarRAMState.regs.get? Register.pma_regions = some [scalarRAMRegion] := by
  simp [scalarRAMState]

private theorem scalarRAMState_htif :
    scalarRAMState.regs.get? Register.htif_tohost_base = some none := by
  simp [scalarRAMState, Std.ExtDHashMap.get?_insert]

theorem scalarRAMState_bare : BareMachine scalarRAMState := by
  refine ⟨?_, ⟨0, scalarRAMState_status, rfl⟩⟩
  simp [scalarRAMState, Std.ExtDHashMap.get?_insert]

theorem scalarRAMState_pmp (a : Addr) (n : Nat) (access : MemoryAccessType mem_payload) :
    (pmpCheck (.Physaddr a) n access .Machine).run scalarRAMState = .ok none scalarRAMState := by
  apply pmp_disabled
  all_goals simp [scalarRAMState, Std.ExtDHashMap.get?_insert]

theorem scalarRAMState_access (a : Addr) (n : Nat) (access : MemoryAccessType mem_payload)
    (within : a.toNat + n ≤ 2 ^ 64)
    (matched : matching_pma_region [scalarRAMRegion] (.Physaddr a) n = some scalarRAMRegion)
    (aligned : is_aligned_paddr (.Physaddr a) n = true)
    (allowed : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ()) :
    PhysicalRAM scalarRAMState a n access := by
  refine ⟨within, pma_aligned _ _ _ _ _ _ scalarRAMState_regions matched aligned ?_,
    scalarRAMState_pmp _ _ _⟩
  rcases allowed with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- An aligned doubleword in the configured RAM window passes all physical checks. -/
theorem scalarRAMState_loadExample :
    PhysicalRAM scalarRAMState 0x80001000 8 (.Load .Data) ∧
    (within_mmio_readable (.Physaddr 0x80001000) 8).run scalarRAMState =
      .ok false scalarRAMState := by
  refine ⟨scalarRAMState_access _ _ _ (by decide) rfl rfl (Or.inl rfl), ?_⟩
  exact (ordinary_mmio _ _ _ scalarRAMState_htif (by decide) (by decide)).1

#print axioms ordinary_mmio
#print axioms pma_aligned
#print axioms pmp_disabled
#print axioms scalarRAMState_loadExample

end Crypto.RISCV64.SailPort
