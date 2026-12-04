import Models.RISCV64SailProjection
import Proofs.AES128CTR.RISCV64Code

/-! Local Sail retirement correspondence for the additional scalar operations
introduced by the linked RV64 crypto routines. -/

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

theorem retireGpr_to (m : Machine) (s : CPU) (view : StateAgrees m s)
    (bytes : Nat) (i : instruction) (dst : Reg) (value : Addr)
    (run : (executeSupported i).run (setNextPC m (s.advance bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.advance bytes).pc) dst value)) :
    RetiresTo m bytes i ((s.advance bytes).put dst value) := by
  obtain ⟨after, retired, registers, ram, system⟩ :=
    retireGpr m s view.regs bytes i dst value run
  exact ⟨after, retired, ⟨registers, view.ram.of_mem_eq ram⟩, system⟩

theorem retireGpr_expanded_to (m : Machine) (s : CPU) (view : StateAgrees m s)
    (bytes : Nat) (i expanded : instruction) (dst : Reg) (value : Addr)
    (redirect : (executeSupported i).run (setNextPC m (s.advance bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (s.advance bytes).pc))
    (run : (executeSupported expanded).run (setNextPC m (s.advance bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.advance bytes).pc) dst value)) :
    RetiresTo m bytes i ((s.advance bytes).put dst value) := by
  let pc := (s.advance bytes).pc
  let next := setNextPC m pc
  let written := writeGpr next dst value
  have hmem : (setPC written pc).mem = m.mem := by
    change (writeGpr next dst value).mem = m.mem
    rw [writeGpr_mem]
    rfl
  refine ⟨setPC written pc, ?_, ⟨((view.regs.next pc).put dst value).setPC pc,
    view.ram.of_mem_eq hmem⟩, ?_⟩
  · exact run_retireScalar_expanded m written s view.regs bytes i expanded pc redirect run
      (by simp [written, next])
  · exact ((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst value)).trans (SystemRegistersAgree.setPC written pc)

theorem hmac_sub_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (d x y : Reg) :
    RetiresTo m 4 (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .SUB))
      (Crypto.HMACSHA256.RISCV64.Op.step (.sub d x y) s) :=
  retireGpr_to m s view 4 _ d _ (run_RTYPE _ s (view.regs.next _) d x y .SUB)

theorem hmac_c_sub_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (d r : cregidx) :
    let dst := index (creg2reg_idx d)
    let rhs := index (creg2reg_idx r)
    RetiresTo m 2 (.C_SUB (d, r)) (Crypto.HMACSHA256.RISCV64.Op.step (.sub dst dst rhs true) s) := by
  intro dst rhs
  cases hdest : creg2reg_idx d with
  | Regidx rd =>
    cases hsource : creg2reg_idx r with
    | Regidx rr =>
      have names : dst = rd ∧ rhs = rr := by simp only [dst, rhs, hdest, hsource, index, and_self]
      obtain ⟨hd, hr⟩ := names
      rw [hd, hr]
      apply retireGpr_expanded_to m s view 2 (.C_SUB (d,r))
        (.RTYPE (.Regidx rr, .Regidx rd, .Regidx rd, .SUB)) rd _
      · rw [executes_expanded (show expanded (.C_SUB (d,r)) = some
          (.ExecuteAs (.RTYPE (.Regidx rr, .Regidx rd, .Regidx rd, .SUB))) by
          simp only [expanded, execute_C_SUB, hdest, hsource])]
        rfl
      · exact run_RTYPE _ s (view.regs.next _) rd rd rr .SUB

theorem hmac_lui_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (d : Reg) (imm : BitVec 20) :
    RetiresTo m 4 (.UTYPE (imm, .Regidx d, .LUI))
      (Crypto.HMACSHA256.RISCV64.Op.step (.lui d ((imm ++ 0#12).signExtend 64)) s) :=
  retireGpr_to m s view 4 _ d _ (run_UTYPE _ s (view.regs.next _) d imm .LUI)

/-- The linked HMAC decoder treats C.LUI as an addition from x0 of the
already expanded upper immediate. Sail retires it through LUI. -/
theorem hmac_c_lui_retires_at_width (m : Machine) (s : CPU) (view : StateAgrees m s)
    (d : Reg) (imm : BitVec 6) (bytes : Nat) :
    let value := (((imm.signExtend 20) ++ 0#12).signExtend 64)
    RetiresTo m bytes (.C_LUI (imm, .Regidx d))
      (Crypto.HMACSHA256.RISCV64.Op.step (.scalar ⟨.addi d 0 value, bytes⟩) s) := by
  intro value
  have hstep : Crypto.HMACSHA256.RISCV64.Op.step (.scalar ⟨.addi d 0 value, bytes⟩) s =
      (s.advance bytes).put d value := by
    simp [Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, show s.reg 0#5 = 0 from reg_zero s]
  rw [hstep]
  exact retireGpr_expanded_to m s view bytes (.C_LUI (imm, .Regidx d))
    (.UTYPE (imm.signExtend 20, .Regidx d, .LUI)) d value rfl
    (run_UTYPE _ s (view.regs.next _) d (imm.signExtend 20) .LUI)

theorem hmac_c_lui_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (d : Reg) (imm : BitVec 6) :
    let value := (((imm.signExtend 20) ++ 0#12).signExtend 64)
    RetiresTo m 2 (.C_LUI (imm, .Regidx d))
      (Crypto.HMACSHA256.RISCV64.Op.step (.scalar ⟨.addi d 0 value, 2⟩) s) :=
  hmac_c_lui_retires_at_width m s view d imm 2

theorem hmac_jal_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (d : Reg) (imm : BitVec 21) (misaValue : Addr)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1)
    (aligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    RetiresTo m 4 (.JAL (imm, .Regidx d))
      (Crypto.HMACSHA256.RISCV64.Op.step (.jal d (imm.signExtend 64)) s) := by
  let link := (s.advance 4).pc
  let target := s.pc + imm.signExtend 64
  let next := setNextPC m link
  let redirected := setNextPC next target
  let written := writeGpr redirected d link
  have hnext := view.regs.next link
  have hsNext := SystemRegistersAgree.setNextPC m link
  have hmisaNext : next.regs.get? .misa = some misaValue :=
    (hsNext .misa (by decide)).trans hmisa
  have effect := run_JAL next s hnext d imm link misaValue
    (lookup_setNextPC m link) aligned hmisaNext hzca
  have hpc : written.regs.get? .nextPC = some target := by
    simp [written, redirected]
  have hmem : (setPC written target).mem = m.mem := by
    change (writeGpr redirected d link).mem = m.mem
    rw [writeGpr_mem]
    rfl
  refine ⟨setPC written target, run_retireScalar m written s view.regs 4 _ _ effect hpc, ?_, ?_⟩
  · exact ⟨((hnext.next target).put d link).setPC target, view.ram.of_mem_eq hmem⟩
  · exact ((hsNext.trans (SystemRegistersAgree.setNextPC next target)).trans
      (SystemRegistersAgree.writeGpr redirected d link)).trans (SystemRegistersAgree.setPC _ _)

theorem keccak_xori_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (d x : Reg) (imm : BitVec 12) :
    RetiresTo m 4 (.ITYPE (imm, .Regidx x, .Regidx d, .XORI))
      (Crypto.Keccak256.RISCV64.Op.step (.xorImmediate d x (imm.signExtend 64)) s) :=
  retireGpr_to m s view 4 _ d _ (run_ITYPE _ s (view.regs.next _) d x imm .XORI)

theorem chacha_addiw_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (d x : Reg) (imm : BitVec 12) :
    RetiresTo m 4 (.ADDIW (imm, .Regidx x, .Regidx d))
      (Crypto.ChaCha20.RISCV64.Op.step (.addImmediateWord d x (imm.signExtend 32) 4) s) :=
  retireGpr_to m s view 4 _ d _ (run_ADDIW _ s (view.regs.next _) d x imm)

theorem chacha_c_addiw_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (d : Reg) (imm : BitVec 6) :
    RetiresTo m 2 (.C_ADDIW (imm, .Regidx d))
      (Crypto.ChaCha20.RISCV64.Op.step (.addImmediateWord d d (imm.signExtend 32) 2) s) := by
  let expanded : instruction := .ADDIW (imm.signExtend 12, .Regidx d, .Regidx d)
  let value := (((s.reg d).setWidth 32) + (imm.signExtend 12).signExtend 32).signExtend 64
  have hExtend : (imm.signExtend 12).signExtend 32 = imm.signExtend 32 := by
    ext i hi
    by_cases h : i < 12
    · simp [BitVec.getElem_signExtend, h]
    · simp [BitVec.getElem_signExtend, h, BitVec.msb_signExtend, show ¬i < 6 by omega]
  have hstep : Crypto.ChaCha20.RISCV64.Op.step (.addImmediateWord d d (imm.signExtend 32) 2) s =
      (s.advance 2).put d value := by
    simp only [Crypto.ChaCha20.RISCV64.Op.step, value, hExtend]
  rw [hstep]
  exact retireGpr_expanded_to m s view 2 (.C_ADDIW (imm, .Regidx d)) expanded d value rfl
    (run_ADDIW _ s (view.regs.next _) d d (imm.signExtend 12))

theorem poly_mul_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (high : Bool) (d x y : Reg) :
    RetiresTo m 4 (mulInstruction high d x y)
      (Crypto.Poly1305.RISCV64.Op.step (.mul high d x y) s) := by
  obtain ⟨after, retired, registers, ram, system⟩ :=
    retireScalar_mul m s view.regs high d x y
  exact ⟨after, retired, ⟨registers, view.ram.of_mem_eq ram⟩, system⟩

theorem poly_sltu_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (d x y : Reg) :
    RetiresTo m 4 (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .SLTU))
      (Crypto.Poly1305.RISCV64.Op.step (.sltu d x y) s) :=
  retireGpr_to m s view 4 _ d _ (run_RTYPE _ s (view.regs.next _) d x y .SLTU)

theorem aes_seqz_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (d x : Reg) :
    RetiresTo m 4 (.ITYPE (1#12, .Regidx x, .Regidx d, .SLTIU))
      (Crypto.AES128CTR.RISCV64.Op.step (.setIfZero d x) s) := by
  have hZero : (s.reg x).toNat < (BitVec.signExtend 64 (1#12)).toNat ↔ s.reg x = 0 := by
    change (s.reg x).toNat < 1 ↔ s.reg x = 0
    rw [← BitVec.toNat_inj]
    change (s.reg x).toNat < 1 ↔ (s.reg x).toNat = 0
    omega
  let next := setNextPC m (s.advance 4).pc
  have effect := run_ITYPE next s (view.regs.next _) d x 1#12 .SLTIU
  simp only [hZero] at effect
  exact retireGpr_to m s view 4 _ d _ effect

theorem aes_xori_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (d x : Reg) (imm : BitVec 12) :
    RetiresTo m 4 (.ITYPE (imm, .Regidx x, .Regidx d, .XORI))
      (Crypto.AES128CTR.RISCV64.Op.step (.xorImmediate d x (imm.signExtend 64)) s) :=
  keccak_xori_retires m s view d x imm

theorem aes_bgez_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (x : Reg) (imm : BitVec 13) (misaValue : Addr)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1)
    (aligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    RetiresTo m 4 (.BTYPE (imm, .Regidx 0, .Regidx x, .BGE))
      (Crypto.AES128CTR.RISCV64.Op.step (.branchNonnegative x (imm.signExtend 64)) s) := by
  let pc := (s.advance 4).pc
  let target := s.pc + imm.signExtend 64
  let next := setNextPC m pc
  let ast : instruction := .BTYPE (imm, .Regidx 0, .Regidx x, .BGE)
  have hnext := view.regs.next pc
  have hsNext := SystemRegistersAgree.setNextPC m pc
  have hmisaNext : next.regs.get? .misa = some misaValue :=
    (hsNext .misa (by decide)).trans hmisa
  have effect := run_BTYPE next s hnext x 0 imm .BGE misaValue aligned hmisaNext hzca
  have htest : branchTaken .BGE (s.reg x) (s.reg 0) = decide (0 ≤ (s.reg x).toInt) := by
    simp only [branchTaken, reg_zero]
    rfl
  by_cases taken : 0 ≤ (s.reg x).toInt
  · have run : (executeSupported ast).run next = .ok (.Retire_Success ()) (setNextPC next target) := by
      simpa only [htest, decide_eq_true taken, if_true] using effect
    have retired := run_retireScalar m (setNextPC next target) s view.regs 4 ast target
      run (lookup_setNextPC next target)
    simp only [Crypto.AES128CTR.RISCV64.Op.step, if_pos taken]
    refine ⟨_, retired, ⟨(hnext.next target).setPC target, view.ram.of_mem_eq rfl⟩, ?_⟩
    exact (hsNext.trans (SystemRegistersAgree.setNextPC next target)).trans
      (SystemRegistersAgree.setPC _ _)
  · have run : (executeSupported ast).run next = .ok (.Retire_Success ()) next := by
      simpa only [htest, decide_eq_false taken, Bool.false_eq_true, if_false] using effect
    have retired := run_retireScalar m next s view.regs 4 ast pc run (lookup_setNextPC m pc)
    simp only [Crypto.AES128CTR.RISCV64.Op.step, if_neg taken]
    exact ⟨_, retired, ⟨hnext.setPC pc, view.ram.of_mem_eq rfl⟩,
      hsNext.trans (SystemRegistersAgree.setPC next pc)⟩

theorem aes_lwu_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (d base : Reg) (imm : BitVec 12) :
    let next := setNextPC m (s.advance 4).pc
    let a := s.reg base + imm.signExtend 64
    BareMachine next → ScalarDataRAM next a 4 → PhysicalRAM next a 4 (.Load .Data) →
    (within_mmio_readable (.Physaddr a) 4).run next = .ok false next →
    s.mem.canRead a 4 = true →
    RetiresTo m 4 (.LOAD (imm, .Regidx base, .Regidx d, true, 4))
      (Crypto.AES128CTR.RISCV64.Op.step (.loadUnsignedWord d base (imm.signExtend 64)) s) := by
  intro next a bare geometry physical ordinary allowed
  have ram := view.ram.of_mem_eq (after := next) rfl
  have effect := execute_LWU_RAM next s base d imm bare (view.regs.next _) ram
    geometry physical ordinary allowed
  exact retireGpr_to m s view 4 _ d _ effect

end Crypto.RISCV64.SailPort
