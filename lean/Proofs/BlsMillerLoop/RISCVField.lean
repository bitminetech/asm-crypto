import Proofs.BlsMillerLoop.RISCVStep
import Proofs.BlsMillerLoop.Areas
import Proofs.BlsFp12Square.RISCVPaired
import Proofs.BlsFp12MulLineStandard.RISCVPaired

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFp12Mul (values element)
open Crypto.BlsMiller (Copied)
open EthLib.Cryptography.Bls (Fp12)

structure SquareArgs (b : Buffers) (s : Crypto.RISCV64.CPU) : Prop where
  input : s.reg 10 = b.f
  result : s.reg 11 = b.work

structure MultiplyArgs (b : Buffers) (s : Crypto.RISCV64.CPU) : Prop where
  input : s.reg 10 = b.f
  line : s.reg 11 = b.work
  result : s.reg 12 = b.temp

variable {s t : Crypto.RISCV64.CPU} {b : Buffers} {k : Stack} {left right : List Row} {r : Row}
  {f : Fp12} {add : Bool} {m out : Arm64.Memory} {v : Crypto.BlsMillerLoop.State}

theorem SquareArgs.areas (a : SquareArgs b s) :
    (BlsFp12Square.RISCV64.layout s).region .input = b.output ∧
    (BlsFp12Square.RISCV64.layout s).region .result = b.squareOut := by
  change record (s.reg 10) = b.output ∧ record (s.reg 11) = b.squareOut
  rw [a.input,a.result]
  exact ⟨rfl,rfl⟩

theorem MultiplyArgs.areas (a : MultiplyArgs b s) :
    BlsFp12MulLineStandard.RISCV64.inputArea s = b.mulIn ∧ BlsFp12MulLineStandard.RISCV64.outputArea s = b.mulOut := by
  constructor
  · funext i
    change source (inputBase (s.reg 10) (s.reg 11) i) = b.mulIn i
    rw [a.input,a.line];rfl
  · change record (s.reg 12) = b.mulOut
    rw [a.result];rfl

theorem SquareArgs.input_eq (a : SquareArgs b s) :
    BlsFp12Square.RISCV64.inputValue s = element (memory s) b.f := by
  change element (memory s) (s.reg 10) = _
  rw [a.input]

theorem SquareArgs.output_eq (a : SquareArgs b s) :
    BlsFp12Square.RISCV64.outputValue s t = values (memory t) b.work := by
  change values (memory t) (s.reg 11) = _
  rw [a.result]

theorem MultiplyArgs.input_eq (a : MultiplyArgs b s) :
    BlsFp12MulLineStandard.RISCV64.inputValue s = operands (memory s) b.f b.work := by
  change operands (memory s) (s.reg 10) (s.reg 11) = _
  rw [a.input,a.line]

theorem MultiplyArgs.output_eq (a : MultiplyArgs b s) :
    BlsFp12MulLineStandard.RISCV64.outputValue s t = values (memory t) b.temp := by
  change values (memory t) (s.reg 12) = _
  rw [a.result]

theorem MultiplyArgs.canonical (a : MultiplyArgs b s)
    (h : Pending b (memory s) add left right r f) :
    BlsFp12MulLineStandard.canonicalInputs (BlsFp12MulLineStandard.RISCV64.inputValue s) := by
  rw [a.input_eq]
  exact h.canonical

theorem SquareArgs.complete (a : SquareArgs b s)
    (h : Holds b (memory s) v) (valid : b.Valid)
    (frame : Unchanged (memory s) out b.entries)
    (value : BlsFp12Square.RISCV64.outputValue s t = BlsFp12Square.reference (BlsFp12Square.RISCV64.inputValue s))
    (copy : Copied (memory t) out b.work b.f 72) : Holds b out (square v) := by
  rw [a.input_eq,a.output_eq] at value
  exact h.after_square valid frame value copy

theorem MultiplyArgs.complete (a : MultiplyArgs b s)
    (h : Pending b (memory s) add left right r f)
    (prev : Walk b m add left (r::right) f) (valid : b.Valid)
    (frame : Unchanged (memory s) out b.entries)
    (value : BlsFp12MulLineStandard.RISCV64.outputValue s t =
      BlsFp12MulLineStandard.reference (BlsFp12MulLineStandard.RISCV64.inputValue s))
    (copy : Copied (memory t) out b.temp b.f 72) : Walk b out add (left ++ [r]) right f := by
  rw [a.input_eq,a.output_eq] at value
  exact h.next prev valid frame value copy

#print axioms SquareArgs.areas
#print axioms MultiplyArgs.areas
#print axioms SquareArgs.input_eq
#print axioms SquareArgs.output_eq
#print axioms MultiplyArgs.input_eq
#print axioms MultiplyArgs.output_eq
#print axioms MultiplyArgs.canonical
#print axioms SquareArgs.complete
#print axioms MultiplyArgs.complete

end Crypto.BlsMillerLoop.RISCV64
