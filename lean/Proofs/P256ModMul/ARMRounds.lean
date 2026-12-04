import Proofs.P256ModMul.ARMProductValue
import Proofs.P256ModMul.ARMCorrectionValue

namespace Crypto.P256.ModMul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (Word)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.FrMul (pack pack_lt)
open Crypto.Kzg.FrMul.ARM64 (TableReads)

def putProduct (offset : Word) : List Arm64.Instr := addLowProducts offset ++ addHighProducts

def loopRegisters (r : Nat) : Bool := decide (r ≤ 7 ∧ r ≠ 1 ∨ r = 30)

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

private theorem modulus_bound (s : Arm64.State) : pack (tableWords s) < radix := by
  simpa only [tableWords, List.length_cons, List.length_nil] using pack_lt (tableWords s)

attribute [local irreducible] runDecoded

set_option maxHeartbeats 4500000 in
theorem round_numeric (s : Arm64.State) (offset : Word)
    (rightRead : s.mem.canRead (s.readReg64 .x2 + offset) 8 = true)
    (constantReads : TableReads s.mem (s.readReg64 .x3))
    (inverseRead : s.mem.canRead (s.readReg64 .x3 + 32#64) 8 = true)
    (bound : pack (lowAccumulator s) < radix + pack (tableWords s)) :
    let digit := s.mem.read64 (s.readReg64 .x2 + offset)
    let inverse := (s.mem.read64 (s.readReg64 .x3 + 32#64)).toNat
    let out := runDecoded (round offset) s
    pack (lowAccumulator out) =
      step (pack (tableWords s)) inverse (pack (multiplicand s)) (pack (lowAccumulator s)) digit.toNat ∧
      out.mem = s.mem ∧ out.status = s.status := by
  let digit := s.mem.read64 (s.readReg64 .x2 + offset)
  let middle := runDecoded (putProduct offset) s
  obtain ⟨product, memory, status⟩ := products_value s offset rightRead
  have growsLess : pack (multiplicand s) * digit.toNat < radix * wordRadix :=
    Nat.mul_lt_mul_of_lt_of_lt (multiplicand_bound s) digit.isLt
  have modulus := modulus_bound s
  have small : pack (accumulator middle) < 2 * wordRadix ^ 5 := by
    rw [show pack (accumulator middle) = _ from product]
    dsimp only [digit] at growsLess
    norm_num [radix, wordRadix] at bound growsLess modulus ⊢
    omega
  have constantPtr : middle.readReg64 .x3 = s.readReg64 .x3 :=
    (product_registers s offset).regs 3#5 (by decide)
  have sameMem : middle.mem = s.mem := memory
  have readable : TableReads middle.mem (middle.readReg64 .x3) := by rw [sameMem, constantPtr]; exact constantReads
  have readsInverse : middle.mem.canRead (middle.readReg64 .x3 + 32#64) 8 = true := by
    rw [sameMem, constantPtr]
    exact inverseRead
  have sameConstants : tableWords middle = tableWords s := by simp only [tableWords, constantPtr, sameMem]
  obtain ⟨reduced, memoryAfter, statusAfter⟩ := correction_numeric middle readable readsInverse small
  dsimp only
  rw [round_parts]
  refine ⟨?_, memoryAfter.trans memory, statusAfter.trans status⟩
  rw [reduced, show pack (accumulator middle) = _ from product, sameConstants, sameMem, constantPtr]
  rfl

end Crypto.P256.ModMul.ARM64
