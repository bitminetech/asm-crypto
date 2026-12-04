import Proofs.BlsFpMul.ARMCorrectionValue
import Proofs.BlsFpMul.ARMProductValue

namespace Crypto.BlsFpMul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (Word)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.FrMul (pack pack_lt)

def putProduct (offset : Word) : List Arm64.Instr := addLowProducts offset ++ addHighProducts

def loopRegisters (r : Nat) : Bool := decide (r = 0 ∨ (2 ≤ r ∧ r ≤ 8) ∨ r = 20 ∨ r = 30)

theorem product_registers (s : Arm64.State) (offset : Word) :
    RegisterFrame loopRegisters s (runDecoded (putProduct offset) s) :=
  decoded_register_frame _ _ _ (by rfl)

theorem round_registers (s : Arm64.State) (offset : Word) :
    RegisterFrame loopRegisters s (runDecoded (round offset) s) :=
  decoded_register_frame _ _ _ (by rfl)

private theorem round_parts (s : Arm64.State) (offset : Word) :
    runDecoded (round offset) s = runDecoded correct (runDecoded (putProduct offset) s) := by
  simp only [round, correct, putProduct, List.append_assoc, run_append]

private theorem multiplicand_bound (s : Arm64.State) : pack (multiplicand s) < radix := by
  simpa only [multiplicand, List.length_cons, List.length_nil] using pack_lt (multiplicand s)

attribute [local irreducible] runDecoded

set_option maxHeartbeats 3000000 in
theorem round_numeric (s : Arm64.State) (offset : Word)
    (rightRead : s.mem.canRead (s.readReg64 .x2 + offset) 8 = true)
    (constantReads : TableReads s.mem (s.readReg64 .x20))
    (inverseRead : s.mem.canRead (s.readReg64 .x20 + 48#64) 8 = true)
    (inverse : s.mem.read64 (s.readReg64 .x20 + 48#64) = BitVec.ofNat 64 negInverse)
    (constants : pack (tableWords s) = Crypto.BlsFpNeg.modulus)
    (bound : pack (lowAccumulator s) < radix + Crypto.BlsFpNeg.modulus) :
    let digit := s.mem.read64 (s.readReg64 .x2 + offset)
    let out := runDecoded (round offset) s
    pack (lowAccumulator out) = step (pack (multiplicand s)) (pack (lowAccumulator s)) digit.toNat ∧
      out.mem = s.mem ∧ out.status = s.status := by
  let digit := s.mem.read64 (s.readReg64 .x2 + offset)
  let middle := runDecoded (putProduct offset) s
  obtain ⟨product, memory, status⟩ := products_value s offset rightRead
  have growsLess : pack (multiplicand s) * digit.toNat < radix * wordRadix :=
    Nat.mul_lt_mul_of_lt_of_lt (multiplicand_bound s) digit.isLt
  have small : pack (accumulator middle) < 2 * wordRadix ^ 7 := by
    rw [show pack (accumulator middle) = _ from product]
    dsimp only [digit] at growsLess
    norm_num [radix, wordRadix, Crypto.BlsFpNeg.modulus] at bound growsLess ⊢
    omega
  have constantPtr : middle.readReg64 .x20 = s.readReg64 .x20 :=
    (product_registers s offset).regs 20#5 (by decide)
  have sameMem : middle.mem = s.mem := memory
  have readable : TableReads middle.mem (middle.readReg64 .x20) := by rw [sameMem, constantPtr]; exact constantReads
  have readsInverse : middle.mem.canRead (middle.readReg64 .x20 + 48#64) 8 = true := by
    rw [sameMem, constantPtr]
    exact inverseRead
  have sameInverse : middle.mem.read64 (middle.readReg64 .x20 + 48#64) = BitVec.ofNat 64 negInverse := by
    rw [sameMem, constantPtr]
    exact inverse
  have sameConstants : pack (tableWords middle) = Crypto.BlsFpNeg.modulus := by
    simpa only [tableWords, constantPtr, sameMem] using constants
  obtain ⟨reduced, memoryAfter, statusAfter⟩ := correction_numeric middle readable readsInverse sameInverse sameConstants small
  change pack (lowAccumulator (runDecoded (round offset) s)) = _ ∧
    (runDecoded (round offset) s).mem = _ ∧ (runDecoded (round offset) s).status = _
  rw [round_parts]
  refine ⟨?_, memoryAfter.trans memory, statusAfter.trans status⟩
  rw [reduced, show pack (accumulator middle) = _ from product]
  rfl

end Crypto.BlsFpMul.ARM64
