import Proofs.BlsFp12CyclotomicPow.RISCVCode
import Proofs.RISCV64.SailOperandProof

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 (CPU Reg Addr reg_zero)
open Crypto.RISCV64.SailPort

theorem negative_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (x : Reg) (imm : BitVec 13) (misaValue : Addr)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1)
    (aligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    RetiresTo m 4 (.BTYPE (imm, .Regidx 0, .Regidx x, .BLT))
      (Op.step (.branchNegative x (imm.signExtend 64)) s) := by
  let pc := (s.advance 4).pc
  let target := s.pc + imm.signExtend 64
  let next := setNextPC m pc
  let ast : instruction := .BTYPE (imm, .Regidx 0, .Regidx x, .BLT)
  have hnext := view.regs.next pc
  have hsNext := SystemRegistersAgree.setNextPC m pc
  have hmisaNext : next.regs.get? .misa = some misaValue :=
    (hsNext .misa (by decide)).trans hmisa
  have effect := run_BTYPE next s hnext x 0 imm .BLT misaValue aligned hmisaNext hzca
  have htest : branchTaken .BLT (s.reg x) (s.reg 0) = decide ((s.reg x).toInt < 0) := by
    simp only [branchTaken, reg_zero]
    rfl
  by_cases taken : (s.reg x).toInt < 0
  · have run : (executeSupported ast).run next = .ok (.Retire_Success ()) (setNextPC next target) := by
      simpa only [htest, decide_eq_true taken, if_true] using effect
    have retired := run_retireScalar m (setNextPC next target) s view.regs 4 ast target
      run (lookup_setNextPC next target)
    simp only [Op.step, if_pos taken]
    refine ⟨_, retired, ⟨(hnext.next target).setPC target, view.ram.of_mem_eq rfl⟩, ?_⟩
    exact (hsNext.trans (SystemRegistersAgree.setNextPC next target)).trans
      (SystemRegistersAgree.setPC _ _)
  · have run : (executeSupported ast).run next = .ok (.Retire_Success ()) next := by
      simpa only [htest, decide_eq_false taken, Bool.false_eq_true, if_false] using effect
    have retired := run_retireScalar m next s view.regs 4 ast pc run (lookup_setNextPC m pc)
    simp only [Op.step, if_neg taken]
    exact ⟨_, retired, ⟨hnext.setPC pc, view.ram.of_mem_eq rfl⟩,
      hsNext.trans (SystemRegistersAgree.setPC next pc)⟩

def Op.accesses : Op → CPU → List Crypto.RISCV64.Access
  | .core op, s => op.accesses s
  | .branchNegative .., s | .branchNonnegative .., s | .shiftRight .., s => [.fetch s.pc 4]

def Op.valid : Op → Bool
  | .core op => validPoly op
  | .branchNegative _ d | .branchNonnegative _ d => d.toNat % 2 == 0
  | .shiftRight .. => true

theorem operands_retire {m : Machine} {s : CPU} {ast : LeanRV64D.instruction} {op : Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : op.valid = true) (mem : OperandMemory s (op.accesses s))
    (projected : sailInstruction (op.width, ast) = some op) : RetiresTo m op.width ast (op.step s) := by
  generalize w : op.width = bytes at projected ⊢
  unfold sailInstruction at projected
  split at projected
  next offset src =>
    obtain rfl := Option.some.inj projected
    cases src
    subst bytes
    exact negative_retires m s view _ _ _ board.misa (by decide)
      (evenAddress_add even (beq_iff_eq.mp legal))
  next offset src =>
    obtain rfl := Option.some.inj projected
    cases src
    subst bytes
    exact aes_bgez_retires m s view _ _ _ board.misa (by decide)
      (evenAddress_add even (beq_iff_eq.mp legal))
  next count src dst =>
    obtain rfl := Option.some.inj projected
    cases count; cases src; cases dst
    subst bytes
    let next := setNextPC m (s.advance 4).pc
    exact retireGpr_to m s view 4 _ _ _ (run_RTYPE next s (view.regs.next _) _ _ _ .SRL)
  next =>
    cases decoded : polyInstruction (bytes, ast) with
    | none => simp [decoded] at projected
    | some inner =>
      have same : Op.core inner = op := by simpa [decoded] using projected
      subst op
      subst bytes
      exact polyOperand_retire board view even legal mem decoded

end Crypto.BlsFp12CyclotomicPow.RISCV64
