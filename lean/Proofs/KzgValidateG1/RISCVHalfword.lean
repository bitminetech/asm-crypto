import Proofs.RISCV64.SailExtensions
import Models.RISCV64SailBoard
import Models.RISCV64SailRun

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

private theorem pageMask_toNat (a : Addr) :
    (a &&& 0xfffffffffffff000#64).toNat = a.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]
  change a.toNat &&& 0xfffffffffffff000 = _
  have hi := Nat.and_div_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have lo := Nat.and_mod_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have bound : a.toNat / 4096 < 2 ^ 52 := by have h := a.isLt; omega
  change (a.toNat &&& 0xfffffffffffff000) / 4096 =
    a.toNat / 4096 &&& (2 ^ 52 - 1) at hi
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow bound] at hi
  change (a.toNat &&& 0xfffffffffffff000) % 4096 = a.toNat % 4096 &&& 0 at lo
  rw [Nat.and_zero] at lo
  omega

private theorem halfword_geometry (s : RAMState) (a : Addr)
    (mask : s.regs.get? Register.mseccfg = some 0)
    (alignment : a.toNat % 2 = 0) : ScalarDataRAM s a 2 := by
  refine ⟨mask, ?_, ?_⟩
  · simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq]
    exact (Int.ofNat_tmod a.toNat 2).symm.trans (congrArg Int.ofNat alignment)
  · have unshift : a + BitVec.ofNat 64 2 - 1 =
        a + BitVec.ofNat 64 (2 - 1) := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have bound := a.isLt
    have page :
        a &&& 0xfffffffffffff000#64 =
          (a + BitVec.ofNat 64 2 - 1) &&& 0xfffffffffffff000#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [unshift, pageMask_toNat, pageMask_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      have lower : (a.toNat % 4096) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 4096 by decide)]
        exact alignment
      norm_num at alignment lower ⊢
      omega
    have sameWidth : Sail.BitVec.addInt a (Int.ofNat 2) = a + BitVec.ofNat 64 2 := by
      simp [Sail.BitVec.addInt]
    have minusOne (x : Addr) : Sail.BitVec.subInt x 1 = x - 1 := rfl
    let pageMask := Sail.BitVec.updateSubrange (ones (n := 64)) 11 0 (zeros (n := 12))
    have expectedMask : pageMask = 0xfffffffffffff000#64 := rfl
    have inPage :
        ((a &&& 0xfffffffffffff000#64) ==
          ((a + BitVec.ofNat 64 2 - 1) &&& 0xfffffffffffff000#64)) = true :=
      beq_iff_eq.mpr page
    change (if (a &&& pageMask) ==
        (Sail.BitVec.subInt (Sail.BitVec.addInt a (Int.ofNat 2)) 1 &&& pageMask)
      then pure (Int.ofNat 2, 0) else _ : SailM (Int × Int)).run s = _
    rw [sameWidth, minusOne, expectedMask, inPage]
    rfl


theorem lhu_fetch_and_retire (m : Machine) (s : CPU) (view : StateAgrees m s)
    (board : ScalarBoard m) (base dst : Reg) (imm : BitVec 12)
    (fetchPlace : FetchPlacement s.mem s.pc)
    (decoded : decodeFetched m (instructionBits s.mem s.pc) =
      some (4, .ok (.LOAD (imm, .Regidx base, .Regidx dst, true, 2)) m))
    (placed : RAMWindow (s.reg base + imm.signExtend 64) 2)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 2 = 0)
    (allowed : s.mem.canRead (s.reg base + imm.signExtend 64) 2 = true) :
    ∃ out, stepScalar.run m = .ok (some (.LOAD (imm, .Regidx base, .Regidx dst, true, 2))) out ∧
      StateAgrees out ((s.advance 4).put dst ((s.mem.read16 (s.reg base + imm.signExtend 64)).zeroExtend 64)) ∧
      SystemRegistersAgree m out := by
  let next := setNextPC m (s.advance 4).pc
  have ready : ScalarBoard next :=
    board.of_system (SystemRegistersAgree.setNextPC m (s.advance 4).pc)
  obtain ⟨out, retired, related, system⟩ :=
    lhu_retires m s view dst base imm ready.bare (halfword_geometry _ _ ready.security aligned)
      (ready.physical placed aligned (.inl rfl)) (ready.ordinary placed).1 allowed
  exact ⟨out, stepScalar_of_fetch (board.fetch view.regs.pc view.ram fetchPlace) decoded
    board.compressed retired, related, system⟩

#print axioms lhu_retires
#print axioms lhu_fetch_and_retire

end Crypto.RISCV64.SailPort
