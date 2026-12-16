import Proofs.BlsG2Mul.RISCVStandardResources
import Proofs.BlsG2Mul.RISCVStandardAmbientReplay

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (Addr Memory Access)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read restricted_write)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem clipped_readonly (scope : BorrowScope) (m : Memory) (p : Addr)
    (original : ((m.perm p).w && !(m.perm p).x) = false) :
    (((restrictMem scope m).perm p).w && !((restrictMem scope m).perm p).x) = false := by
  by_cases held : scope.protected p
  · by_cases exclusive : scope.exclusive p
    all_goals
      cases cell : m.cells p with
      | none => simp [Crypto.BlsFp6Mul.RISCV64.restrictMem, Crypto.BlsFp6Mul.RISCV64.restrictPerm,
          Arm64.Memory.perm, cell, held, exclusive, Arm64.Perm.rwx] at original ⊢
      | some c =>
        rcases c with ⟨perm, byte⟩
        cases perm <;> simp [Crypto.BlsFp6Mul.RISCV64.restrictMem, Crypto.BlsFp6Mul.RISCV64.restrictPerm,
          Arm64.Memory.perm, cell, held, exclusive, Arm64.Perm.rwx] at original ⊢
        all_goals exact original
  · have exclusive : ¬scope.exclusive p := fun h => held (.inr h)
    cases cell : m.cells p with
    | none => simp [Crypto.BlsFp6Mul.RISCV64.restrictMem, Crypto.BlsFp6Mul.RISCV64.restrictPerm,
        Arm64.Memory.perm, cell, held, Arm64.Perm.rwx]
    | some c =>
      rcases c with ⟨perm, byte⟩
      cases perm <;> simp [Crypto.BlsFp6Mul.RISCV64.restrictMem, Crypto.BlsFp6Mul.RISCV64.restrictPerm,
        Arm64.Memory.perm, cell, held, Arm64.Perm.rwx]

theorem clipped_loaded {I : Type} (scope : BorrowScope) (m : Memory) (images : Crypto.RISCV64.Linked.Images I)
    (loaded : Crypto.RISCV64.Linked.Loaded images m) :
    Crypto.RISCV64.Linked.Loaded images (restrictMem scope m) := by
  refine ⟨?_,?_⟩
  · intro r i hi
    have h := loaded.bytes r i hi
    change UInt8.ofBitVec ((restrictMem scope m).read8 (images.address r + BitVec.ofNat 64 i)) = _
    change UInt8.ofBitVec (m.read8 (images.address r + BitVec.ofNat 64 i)) = _ at h
    simpa only [Crypto.BlsFp6Mul.RISCV64.restricted_read8] using h
  · intro r i hi
    exact clipped_readonly scope m _ (loaded.readOnly r i hi)

#print axioms clipped_loaded
end Crypto.BlsG2Mul.Standard.RISCV64
