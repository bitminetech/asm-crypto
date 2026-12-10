import Proofs.BlsFpPow.ARMStandardResources
import Proofs.BlsFpPow.ARMScan
import Proofs.BlsFpPow.ExponentLayout

namespace Crypto.BlsFpPow.ARM64.Standard

open Crypto.BlsFpPow.ARM64 (EncodedExponent)

open Arm64
open Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul (limbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def Invocation.exponentWords {base : Word} (c : Invocation base) : Words :=
  readWords c.cpu.mem (exponentArea c.cpu).base

private theorem read_exponent_word {base : Word} (c : Invocation base) (i : Fin 6) :
    c.cpu.mem.read64 ((exponentArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (limbs c.exponentWords)[i.val]'(by simpa [limbs] using i.isLt) := by
  fin_cases i <;> simp [Invocation.exponentWords, readWords, limbs]

theorem exponent_available {base : Word} (c : Invocation base) {s : State} (work : WorkingMemory c s) (address : s.readReg64 .x20 = (exponentArea c.cpu).base) :
    EncodedExponent s c.exponentWords.value := by
  intro k
  rw [address]
  have fits : 8 * k.val + 8 ≤ (exponentArea c.cpu).bytes := by
    change _ ≤ 48
    have := k.isLt
    omega
  refine ⟨work.readable _ _ (caller_region_read _ _ c.validExponent c.exponentRead _ _ fits), ?_⟩
  rw [exponent_from_limbs, ← read_exponent_word c k]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply work.sameOutsideStack
  intro stack
  exact c.stackExponent _ ⟨stack, caller_region_contains_offset _ c.validExponent _ (by have := j.isLt; omega)⟩

end Crypto.BlsFpPow.ARM64.Standard
