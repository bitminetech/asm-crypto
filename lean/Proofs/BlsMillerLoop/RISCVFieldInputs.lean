import Proofs.BlsMillerLoop.RISCVFieldTable

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFp12MulLineStandard (Operand Layout)
open Crypto.BlsFp12MulLineStandard.RISCV64 (layout inputValue)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp6Mul (reduced coefficients)
open EthLib.Cryptography.Bls (Fp12)

variable {s : Crypto.RISCV64.CPU} {b : Buffers} {add : Bool} {left right : List Row} {r : Row} {f : Fp12}

theorem line_coefficients (s : Crypto.RISCV64.CPU) (i : Fin 3 × Fin 3) :
    Crypto.BlsFp12MulLineStandard.RISCV64.read (Crypto.BlsFp12MulLineStandard.RISCV64.layout s) s.mem (.input i) = BlsFp12MulLineStandard.inputs (inputValue s) i := by
  rcases i with ⟨b, i⟩
  fin_cases i <;>
    simp [BlsFp12MulLineStandard.inputs, inputValue, readFp6, Crypto.BlsFp12MulLineStandard.RISCV64.read, Crypto.BlsFp6Neg.gatherFp6, Crypto.BlsFp6Neg.readFp2,
      coefficients, Crypto.BlsFp6MulV.representative, Crypto.BlsFp6Neg.Coefficients.bytes,
      Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words,
      Operand.address, Operand.offset, Operand.group, Layout.group,
      Crypto.BlsFp6Neg.coefficientRegion, Crypto.BlsFp6Neg.coefficientOffset] <;> exact ⟨rfl, rfl⟩

theorem MultiplyArgs.reduced (a : MultiplyArgs b s)
    (pending : Pending b (memory s) add left right r f) (i : Fin 3 × Fin 3) :
    Crypto.BlsFp6Mul.reduced (Crypto.BlsFp12MulLineStandard.RISCV64.read (Crypto.BlsFp12MulLineStandard.RISCV64.layout s) s.mem (.input i)) := by
  rw [line_coefficients]
  exact a.canonical pending i.1 i.2

theorem SquareArgs.valid (a : SquareArgs b s) (acc : Acc (memory s) b.f f) (i : Fin 2) :
    (BlsFp12Square.coefficients (BlsFp12Square.RISCV64.layout s) (memory s) .input i).canonical := by
  change (BlsFp6Neg.readFp6 (memory s) (BlsFp12Mul.coefficientAt (s.reg 10) i)).canonical
  rw [a.input]
  exact acc.canonical i

#print axioms line_coefficients
#print axioms MultiplyArgs.reduced
#print axioms SquareArgs.valid

end Crypto.BlsMillerLoop.RISCV64
