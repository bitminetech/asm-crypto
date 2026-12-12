import Proofs.KzgFrPow.ARMResult
import Proofs.BlsFp12Mul.ARMBorrowView

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (code_view restrict_byte_read restrict_byte_write)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

noncomputable def borrowedCPU {base : Word} (c : Invocation base) : State :=
  {c.cpu with mem := restrictMem (scope base c.cpu) c.cpu.mem}

noncomputable def Invocation.borrowed {base : Word} (c : Invocation base) : Invocation base :=
  { c with
    cpu := borrowedCPU c
    code := by
      apply code_view c.code
      intro i hi
      have n : (imageAt base .power).code.length = 260 := by change (imageAt 0 .power).code.length = 260; decide +kernel
      rw [n] at hi
      exact .inl (.inl (caller_region_contains_offset _ c.codeValid i hi))
    multiply := by
      apply code_view c.multiply
      intro i hi
      have n : (imageAt base .product).code.length = 876 := by
        simp only [imageAt, Crypto.Kzg.FrMul.ARM64.program, Crypto.Poly1305.ARM64.routineImage,
          Crypto.HMACSHA256.ARM64.programAt]
        decide +kernel
      rw [n] at hi
      exact .inl (.inr (.inl (caller_region_contains_offset _ c.multiplyValid i hi)))
    readInput := fun p h => restrict_byte_read (sc := scope base c.cpu)
      (.inl (.inr (.inr (.inr (.inr (.inl h)))))) (c.readInput p h)
    readExponent := fun p h => restrict_byte_read (sc := scope base c.cpu)
      (.inl (.inr (.inr (.inr (.inr (.inr h)))))) (c.readExponent p h)
    readOne := fun p h => restrict_byte_read (sc := scope base c.cpu)
      (.inl (.inr (.inr (.inr (.inl h))))) (c.readOne p h)
    readConstants := fun p h => restrict_byte_read (sc := scope base c.cpu)
      (.inl (.inr (.inr (.inl h)))) (c.readConstants p h)
    readStack := fun p h => restrict_byte_read (sc := scope base c.cpu) (.inr (.inl h)) (c.readStack p h)
    writeStack := fun p h => restrict_byte_write (sc := scope base c.cpu) (.inl h) (c.writeStack p h)
    writeResult := fun p h => restrict_byte_write (sc := scope base c.cpu) (.inr h) (c.writeResult p h)
    canonical := by simpa only [borrowedCPU, readLimbs, restricted_read64] using c.canonical
    oneValue := by simpa only [borrowedCPU, readLimbs, restricted_read64] using c.oneValue
    constantsValue := by simpa only [borrowedCPU, readLimbs, restricted_read64] using c.constantsValue
    inverseValue := (restricted_read64 _ _ _).trans c.inverseValue }

theorem Invocation.borrowed_exponent {base : Word} (c : Invocation base) :
    exponentAt c.borrowed.cpu = exponentAt c.cpu := by
  unfold exponentAt
  change ExponentWords.ofNat (readLimbs _ (exponentRegion c.cpu).base).value =
    ExponentWords.ofNat (readLimbs _ (exponentRegion c.cpu).base).value
  simp only [Invocation.borrowed, borrowedCPU, readLimbs, restricted_read64]

end Crypto.Kzg.FrPow.ARM64
