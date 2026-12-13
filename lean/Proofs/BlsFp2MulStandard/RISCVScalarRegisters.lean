import Proofs.BlsFp2MulStandard.RISCVScalarResult
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsFp2MulStandard.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (runDecoded run_keeps_register run_core)
open Crypto.BlsFpNeg (Words)
open Crypto.Kzg.FrMul.RISCV64 (saveRegs)

def Untouched (r : Reg) : Prop := r ∈ ([3, 4, 8, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg)

structure CapturedRegisters (s t : CPU) : Prop where
  out : t.reg 9 = s.reg 9
  left : t.reg 18 = s.reg 18
  right : t.reg 19 = s.reg 19
  untouched : ∀ r, Untouched r → t.reg r = s.reg r

set_option maxRecDepth 14000 in
theorem addition_registers (s : CPU) :
    CapturedRegisters s (runDecoded Crypto.BlsFpAdd.RISCV64.Standard.fullCode s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first | (apply run_keeps_register; decide +kernel) |
    (intro r h; simp [Untouched] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply run_keeps_register <;> decide +kernel)

set_option maxRecDepth 14000 in
theorem subtraction_registers (s : CPU) :
    CapturedRegisters s (runDecoded Crypto.BlsFpSub.RISCV64.Standard.fullCode s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first | (apply run_keeps_register; decide +kernel) |
    (intro r h; simp [Untouched] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply run_keeps_register <;> decide +kernel)

theorem multiplication_registers {curr out : CPU} {answer : Words}
    (foot : Crypto.BlsFpMul.RISCV64.StandardCall.Footprints curr) (effect : Crypto.BlsFpMul.RISCV64.StandardCall.SerialResult curr out answer)
    (executed : runDecoded montgomeryCode curr = out) :
    CapturedRegisters curr out := by
  refine ⟨Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved curr out answer foot effect (9,1) (by decide),
    Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved curr out answer foot effect (18,2) (by decide),
    Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved curr out answer foot effect (19,3) (by decide), ?_⟩
  intro r h
  simp [Untouched] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · rw [← executed]
    apply run_keeps_register
    decide +kernel
  · rw [← executed]
    apply run_keeps_register
    decide +kernel
  · exact Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved curr out answer foot effect (8,0) (by decide)
  · exact Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved curr out answer foot effect (20,4) (by decide)
  · exact Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved curr out answer foot effect (21,5) (by decide)
  · exact Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved curr out answer foot effect (22,6) (by decide)
  · exact Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved curr out answer foot effect (23,7) (by decide)
  · exact Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved curr out answer foot effect (24,8) (by decide)
  · rw [← executed]
    apply run_keeps_register
    decide +kernel
  · rw [← executed]
    apply run_keeps_register
    decide +kernel
  · rw [← executed]
    apply run_keeps_register
    decide +kernel

end Crypto.BlsFp2MulStandard.RISCV64
