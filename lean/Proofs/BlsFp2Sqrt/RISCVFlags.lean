import Proofs.BlsFp2Sqrt.RISCVSelect

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_zero reg_put reg_advance pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp2Sqrt (mask)

def normFlag : Op := .setIfZero 19 15
def realInputMask : List Op := [.setIfZero 15 5, .core (.core (.core (.sub 15 0 15 false)))]
def swapMask : List Op := [.core (.sltu 8 0 15), .core (.core (.core (.sub 8 0 8 false)))]

theorem flag_image :
    checkFragment riscvInstructions 118 [normFlag] = true ∧
    checkFragment riscvInstructions 172 realInputMask = true ∧
    checkFragment riscvInstructions 250 swapMask = true := by
  decide +kernel

theorem norm_flag_value (s : CPU) :
    (normFlag.step s).reg 19 = (if s.reg 15#5 = 0#64 then 1 else 0) := by
  change ((s.advance 4).put 19 (if s.reg 15#5 = 0#64 then 1 else 0)).reg 19 = _
  simp [reg_put]

theorem step_inverse (s : CPU) (r : Reg) :
    (Op.core (.core (.core (.sub r 0 r false)))).step s = (s.advance 4).put r (-s.reg r) := by
  change (s.advance 4).put r (s.reg 0 - s.reg r) = _
  rw [reg_zero]
  exact congrArg ((s.advance 4).put r) (BitVec.zero_sub (s.reg r))

private theorem step_nonzero (s : CPU) :
    (Op.core (.sltu 8 0 15)).step s =
      (s.advance 4).put 8 (if s.reg 15#5 = 0#64 then 0 else 1) := by
  change (s.advance 4).put 8 (if (s.reg 0).toNat < (s.reg 15#5).toNat then 1 else 0) = _
  rw [reg_zero]
  by_cases zero : s.reg 15#5 = 0#64
  · simp [zero]
  · have positive : 0 < (s.reg 15#5).toNat := by
      by_contra notPositive
      exact zero (BitVec.eq_of_toNat_eq (by simp; omega))
    simp [zero, positive]

theorem input_mask_value (s : CPU) :
    (runDecoded realInputMask s).reg 15 = mask (s.reg 5#5 == 0) := by
  change ((Op.core (.core (.core (.sub 15 0 15 false)))).step
    ((s.advance 4).put 15 (if s.reg 5#5 = 0#64 then 1 else 0))).reg 15 = _
  rw [step_inverse]
  simp only [reg_put, reg_advance]
  by_cases zero : s.reg 5#5 = 0#64 <;> simp [zero, mask]

theorem swap_mask_value (s : CPU) :
    (runDecoded swapMask s).reg 8 = mask (!(s.reg 15#5 == 0)) := by
  change ((Op.core (.core (.core (.sub 8 0 8 false)))).step
    ((Op.core (.sltu 8 0 15)).step s)).reg 8 = _
  rw [step_nonzero, step_inverse]
  simp only [reg_put, reg_advance]
  by_cases zero : s.reg 15#5 = 0#64 <;> simp [zero, mask]

end Crypto.BlsFp2Sqrt.RISCV64
