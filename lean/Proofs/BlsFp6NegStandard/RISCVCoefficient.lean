import Proofs.BlsFp2NegStandard.RISCVSerial
import Proofs.BlsFp6Neg.NestedRegions

namespace Crypto.BlsFp6NegStandard.RISCV64

open Crypto.BlsFp6Neg

open Crypto.BlsFp2NegStandard.RISCV64 (Boundary execute readCoefficients subtracted destination firstMemory resultMemory stack
  serial high_distance)
open Crypto.BlsFp2Add.RISCV64 (reservedMemory)
open Crypto.BlsFp2Add.ARM64 (original_words lowOutside words_from_read)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord writeWords)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.X25519.Add (Word)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)

private theorem stored_coefficients (m : Crypto.RISCV64.Memory) (p : Word) (low high : Words) :
    readCoefficients (writeWords (writeWords m p low) (p + 48#64) high) p = ⟨low, high⟩ := by
  let first := writeWords m p low
  let both := writeWords first (p + 48#64) high
  have lo : readWords both p = low := by
    rw [show readWords both p = readWords first p from original_words first (p + 48#64) p high (lowOutside p)]
    apply words_from_read
    intro i
    exact writeWords_word m p (nthWord low) 6 i.val i.isLt (by decide)
  have hi : readWords both (p + 48#64) = high := by
    apply words_from_read
    intro i
    exact writeWords_word first (p + 48#64) (nthWord high) 6 i.val i.isLt (by decide)
  exact congrArg₂ Coefficients.mk lo hi

private theorem result_words (s : CPU) : readCoefficients (resultMemory s) (destination s).base = subtracted s :=
  stored_coefficients (reservedMemory s) (destination s).base (subtracted s).c0 (subtracted s).c1

structure CoefficientEffect (s out : CPU) : Prop where
  statusCode : out.reg 10#5 = 0#64
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = s.reg r
  value : readCoefficients out.mem (destination s).base = subtracted s
  pc : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  frame : ∀ p, ¬(destination s).Contains p → ¬(Crypto.BlsFp2NegStandard.RISCV64.stack s).Contains p → out.mem.cells p = s.mem.cells p

attribute [local irreducible] destination stack firstMemory resultMemory reservedMemory readCoefficients subtracted

private theorem result_frame (s : CPU) (b : Boundary s) (p : Addr)
    (dst : ¬(destination s).Contains p) (stk : ¬(stack s).Contains p) :
    (resultMemory s).cells p = s.mem.cells p := by
  have outputOutside : 96 ≤ (p - (destination s).base).toNat := by
    simpa only [destination] using caller_outside_delta _ b.dstValid p dst
  have stackOutside : 112 ≤ (p - (stack s).base).toNat := by
    simpa only [stack] using caller_outside_delta _ b.stackValid p stk
  calc
    _ = (firstMemory s).cells p := by
      unfold resultMemory
      exact writeWords_outside _ _ (nthWord (subtracted s).c1) 6 p (high_distance outputOutside)
    _ = (reservedMemory s).cells p := by
      unfold firstMemory
      exact writeWords_outside _ _ (nthWord (subtracted s).c0) 6 p
        (Nat.le_trans (by decide : 48 ≤ 96) outputOutside)
    _ = _ := by
      unfold reservedMemory
      unfold stack at stackOutside
      exact writeWords_outside _ _ (fun i => s.reg (frameSlot i).register) 13 p
        (Nat.le_trans (by decide : 104 ≤ 112) stackOutside)

set_option maxRecDepth 8192 in
theorem coefficient_effect (s : CPU) (b : Boundary s) : CoefficientEffect s (execute s) := by
  have result := serial s b
  refine ⟨result.statusCode, result.fixed, (congrArg (fun m => readCoefficients m (destination s).base) result.memory).trans
    (result_words s), result.pc, result.stack, result.restored, ?_⟩
  intro p outside outsideStack
  exact (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) result.memory).trans
    (result_frame s b p outside outsideStack)

end Crypto.BlsFp6NegStandard.RISCV64
