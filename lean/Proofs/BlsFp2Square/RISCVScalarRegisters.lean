import Proofs.BlsFp2Square.RISCVScalarResult
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsFp2Square.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (runDecoded run_keeps_register)
open Crypto.BlsFpNeg (Words)
open Crypto.Kzg.FrMul.RISCV64 (saveRegs)

structure CapturedRegisters (s t : CPU) : Prop where
  out : t.reg 9 = s.reg 9
  left : t.reg 18 = s.reg 18
  right : t.reg 19 = s.reg 19

set_option maxRecDepth 14000 in
theorem addition_registers (s : CPU) :
    CapturedRegisters s (runDecoded Crypto.BlsFpAdd.RISCV64.code s) := by
  constructor <;> apply run_keeps_register <;> decide +kernel

set_option maxRecDepth 14000 in
theorem subtraction_registers (s : CPU) :
    CapturedRegisters s (runDecoded Crypto.BlsFpSub.RISCV64.code s) := by
  constructor <;> apply run_keeps_register <;> decide +kernel

theorem multiplication_registers {curr out : CPU} {answer : Words}
    (foot : Crypto.BlsFpMul.RISCV64.Footprints curr) (effect : Crypto.BlsFpMul.RISCV64.SerialResult curr out answer) :
    CapturedRegisters curr out := by
  refine ⟨Crypto.BlsFpMul.RISCV64.restore_saved curr out answer foot effect (9,1) (by decide),
    Crypto.BlsFpMul.RISCV64.restore_saved curr out answer foot effect (18,2) (by decide),
    Crypto.BlsFpMul.RISCV64.restore_saved curr out answer foot effect (19,3) (by decide)⟩

end Crypto.BlsFp2Square.RISCV64
