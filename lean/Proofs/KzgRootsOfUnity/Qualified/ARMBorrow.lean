import Proofs.KzgRootsOfUnity.Qualified.ARMSerial

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment)
open Crypto.ARM64.Imported (InstructionObservation CPUProjection observedAccessEvent projection_read64
  caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (code_view restrict_byte_read restrict_byte_write)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

noncomputable def borrowedState (base : Word) (s : State) (order : Nat) : State :=
  { s with mem := restrictMem (scope base s order) s.mem }

private theorem code_covers (base : Word) (s : State) (tag : Code) :
    ∃ r ∈ fixedRegions base s,
      r.base = (imageAt base tag).base ∧ r.bytes = (imageAt base tag).code.length := by
  cases tag
  · exact ⟨rootCode base, by simp [fixedRegions], rfl, by change 252 = (imageAt 0 .roots).code.length; decide +kernel⟩
  · exact ⟨Crypto.Kzg.FrFromU64.ARM64.codeRegion (fromU64Base base), by simp [fixedRegions],
      rfl, by
        simp only [imageAt, FrFromU64.ARM64.codeImage, FrFromU64.ARM64.codeRegion,
          Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt]
        decide +kernel⟩
  · exact ⟨Crypto.Kzg.FrPow.ARM64.codeRegion (powerBase base), by simp [fixedRegions],
      rfl, by
        simp only [imageAt, FrPow.ARM64.powerImage, FrPow.ARM64.codeRegion,
          Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt]
        decide +kernel⟩
  · exact ⟨Crypto.Kzg.FrMul.ARM64.programRegion (multiplyBase base), by simp [fixedRegions],
      rfl, by
        simp only [imageAt, FrMul.ARM64.program, FrMul.ARM64.programRegion,
          Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt]
        decide +kernel⟩

theorem Invocation.borrowed {base : Word} {s : State} {order : Nat} (a : Invocation base s order) :
    ScopedInvocation base (borrowedState base s order) order := by
  have limits := restricted_scope (scope base s order) s.mem
  refine ⟨{ a with
    loaded := ?_
    orderValue := ?_
    stackRead := fun p h => restrict_byte_read (.inr (.inl h)) (a.stackRead p h)
    stackWrite := fun p h => restrict_byte_write (.inl h) (a.stackWrite p h)
    tableRead := fun p h => restrict_byte_read (.inr (.inr h)) (a.tableRead p h)
    tableWrite := fun p h => restrict_byte_write (.inr h) (a.tableWrite p h)
    sharedRead := fun r fixed p h => restrict_byte_read (.inl ⟨r, fixed, h⟩) (a.sharedRead r fixed p h)
    exponentBytes := fun i => (restricted_read64 _ _ _).trans (a.exponentBytes i)
    oneBytes := by simpa only [borrowedState, readLimbs, restricted_read64] using a.oneBytes
    powerOneBytes := by simpa only [borrowedState, readLimbs, restricted_read64] using a.powerOneBytes
    radixBytes := by simpa only [borrowedState, readLimbs, restricted_read64] using a.radixBytes
    modulusBytes := by simpa only [borrowedState, readLimbs, restricted_read64] using a.modulusBytes
    inverseBytes := (restricted_read64 _ _ _).trans a.inverseBytes },
    ⟨limits.read, limits.exec, limits.write⟩⟩
  · exact (restricted_read64 _ _ _).trans a.orderValue
  · intro tag
    apply code_view (a.loaded tag)
    obtain ⟨r, fixed, address, bytes⟩ := code_covers base s tag
    intro i fit
    rw [← address]
    exact .inl ⟨r, fixed, caller_region_contains_offset _ (a.validFixed _ fixed) i (bytes ▸ fit)⟩

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
