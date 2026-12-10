import Proofs.BlsG1Mul.RISCVStandardEntryPair
import Proofs.BlsG1Mul.RISCVStandardAmbientReplay

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (Addr Memory Access)
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read restricted_write)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem clipped_readable (scope : BorrowScope) (m : Memory) (r : Region)
    (source : Readable m r) (held : ∀ p, r.Contains p → scope.protected p) :
    Readable (restrictMem scope m) r := by
  refine ⟨source.valid, ?_⟩
  intro p hp
  have one : ∀ i < 1, scope.protected (p + BitVec.ofNat 64 i) := by
    intro i hi
    have eq : i = 0 := by omega
    subst i
    simpa using held p hp
  rw [restricted_read one]
  exact source.read p hp

theorem clipped_read_window (scope : BorrowScope) (m : Memory) (r : Region)
    (valid : r.Valid) (window : Crypto.BlsG1Add.Standard.RISCV64.ReadWindow r m)
    (held : ∀ p, r.Contains p → scope.protected p) :
    Crypto.BlsG1Add.Standard.RISCV64.ReadWindow r (restrictMem scope m) := by
  intro i aligned fit
  have coverage : ∀ j < 8, scope.protected (r.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
    intro j hj
    apply held
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by omega)
  simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, restricted_read coverage] using window i aligned fit

theorem clipped_write_window (scope : BorrowScope) (m : Memory) (r : Region)
    (valid : r.Valid) (window : Crypto.BlsG1Add.Standard.RISCV64.WriteWindow r m)
    (held : ∀ p, r.Contains p → scope.exclusive p) :
    Crypto.BlsG1Add.Standard.RISCV64.WriteWindow r (restrictMem scope m) := by
  intro i aligned fit
  have coverage : ∀ j < 8, scope.exclusive (r.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
    intro j hj
    apply held
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by omega)
  simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, restricted_write coverage] using window i aligned fit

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

#print axioms clipped_readable
#print axioms clipped_read_window
#print axioms clipped_write_window
#print axioms clipped_loaded
end Crypto.BlsG1Mul.Standard.RISCV64
