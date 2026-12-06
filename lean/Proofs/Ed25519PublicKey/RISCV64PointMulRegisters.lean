import Proofs.Ed25519PublicKey.RISCV64PointMulResult

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Instruction)
open Crypto.Poly1305.RISCV64 (execute Op)

def mulInvariantReg (r : Reg) : Prop := r = 8#5 ∨ r = 9#5

private theorem save_double_args (s : CPU) (r : Reg) (kept : mulInvariantReg r) :
    (doubleEntry s).reg r = s.reg r := by
  rcases kept with rfl | rfl <;>
    simp (config := {decide := true}) [doubleEntry, pointDoubleCall, execute, Op.step,
      Crypto.SHA512Block.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.advance, CPU.put, CPU.reg]

private theorem save_add_args (s : CPU) (r : Reg) (kept : mulInvariantReg r) :
    (addEntry s).reg r = s.reg r := by
  rcases kept with rfl | rfl <;>
    simp (config := {decide := true}) [addEntry, pointAddCall, execute, Op.step,
      Crypto.SHA512Block.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.advance, CPU.put, CPU.reg]

private theorem save_mask_regs (s : CPU) (r : Reg) (kept : mulInvariantReg r) :
    (maskRun s).reg r = s.reg r := by
  rcases kept with rfl | rfl
  · rw [maskRun_split]
    simp (config := {decide := true}) [maskLoaded, maskShifted, maskLoadCode, maskTailCode, execute,
      Crypto.Poly1305.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put, CPU.reg]
  · exact (pointMask_effect s).scalar

private theorem save_select_regs (s : CPU) (r : Reg) (kept : mulInvariantReg r) :
    (execute pointSelectWord s).reg r = s.reg r := by
  apply pointSelectWord_keeps
  all_goals rcases kept with rfl | rfl <;> decide

private theorem save_latch_regs (s : CPU) (r : Reg) (kept : mulInvariantReg r) :
    (afterScalarLatch s).reg r = s.reg r := by
  let mid := (s.advance 2).put 18#5 (s.reg 18#5 + (-1#64))
  change ((Crypto.AES128CTR.RISCV64.Op.branchNonnegative 18#5 (-82#64)).step mid).reg r = _
  simp only [Crypto.AES128CTR.RISCV64.Op.step]
  split <;> rcases kept with rfl | rfl <;> simp (config := {decide := true}) [mid, CPU.reg, CPU.put, CPU.advance]

private theorem save_choice (s : CPU) (r : Reg) (kept : mulInvariantReg r) (n : Nat) :
    (selectLoop s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih => exact (save_select_regs (selectLoop s n) r kept).trans ih

private theorem save_core_regs (s : CPU) (r : Reg) (kept : mulInvariantReg r)
    (f : PointOperation) (inv : PointCoreInput f s) (saved : PointCoreSaved f s) :
    (pointReturned f s).reg r = s.reg r := by
  rcases kept with rfl | rfl
  · exact (pointCore_abi f s inv saved).regs ⟨1, by decide⟩
  · exact (pointCore_abi f s inv saved).regs ⟨2, by decide⟩

set_option maxRecDepth 8192 in
theorem mulAdded_keeps (s : CPU) (inv : PointMulIterationGeometry s) (r : Reg) (kept : mulInvariantReg r) :
    (mulAdded s).reg r = s.reg r := by
  have doubled : (mulDoubled s).reg r = s.reg r :=
    (save_core_regs (doubleEntry s) r kept .doubling inv.beforeDouble inv.doubleFrame).trans
      (save_double_args s r kept)
  have added : (mulAdded s).reg r = (mulDoubled s).reg r :=
    (save_core_regs (addEntry (mulDoubled s)) r kept .addition inv.beforeAdd inv.addFrame).trans
      (save_add_args (mulDoubled s) r kept)
  exact added.trans doubled

set_option maxRecDepth 8192 in
theorem mulIteration_keeps (s : CPU) (inv : PointMulIterationGeometry s) (r : Reg) (kept : mulInvariantReg r) :
    (mulIteration s).reg r = s.reg r := by
  have masked : (mulMasked s).reg r = (mulAdded s).reg r := save_mask_regs (mulAdded s) r kept
  have select : (mulSelected s).reg r = (mulMasked s).reg r := save_choice _ _ kept 16
  exact (save_latch_regs _ _ kept).trans (select.trans (masked.trans (mulAdded_keeps s inv r kept)))

theorem mulLoop_keeps (s : CPU) (r : Reg) (kept : mulInvariantReg r) (n : Nat)
    (geometry : ∀ i < n, PointMulIterationGeometry (mulLoop s i)) : (mulLoop s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (mulIteration_keeps (mulLoop s n) (geometry n (by omega)) r kept).trans (ih (fun i bound => geometry i (by omega)))

end Crypto.Ed25519.PublicKey.RISCV64
