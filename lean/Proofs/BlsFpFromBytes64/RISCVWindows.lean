import Proofs.BlsFpFromBytes64.RISCVInvocation
import Proofs.ARM64.ImportedFetchMemory

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (Access Addr)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)

theorem window {m : Arm64.Memory} {r : Region} {test : Option Arm64.Perm → Bool}
    (valid : r.Valid) (granted : ∀ p, r.Contains p → test (m.perm p) = true)
    (off count : Nat) (fits : off + count ≤ r.bytes) :
    m.allPerm test (r.base + BitVec.ofNat 64 off) count = true := by
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact granted _ (caller_region_contains_offset _ valid _ (by omega))

theorem add_aligned {start : Addr} {off : Nat} (base : start.toNat % 8 = 0)
    (offset : off % 8 = 0) :
    (start + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have mul : 8 ∣ 2 ^ 64 := by decide
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ mul, Nat.add_mod _ _ 8, base,
    offset, Nat.zero_add, Nat.zero_mod]

private theorem not_lazy_window (m : Arm64.Memory) (base : Addr) (count : Nat)
    (grant : ∀ j < count, m.isLazyFree (base + BitVec.ofNat 64 j) = false) :
    m.allNoLazyFree base count = true := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih =>
    have first : m.isLazyFree base = false := by simpa using grant 0 (by omega)
    simp only [Arm64.Memory.allNoLazyFree, first, Bool.not_false, Bool.true_and]
    apply ih
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact grant _ (by omega)

theorem double_read_window {m : Arm64.Memory} {r : Region} (valid : r.Valid)
    (aligned : r.base.toNat % 8 = 0) (granted : ∀ p, r.Contains p → m.canRead p 1 = true)
    (off : Nat) (multiple : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  have perm (p : Addr) (h : r.Contains p) : (m.perm p).r = true ∧ m.isLazyFree p = false := by
    simpa [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree] using granted p h
  simp only [Access.permitted, show Crypto.RISCV64.Width.double.bytes = 8 by decide,
    add_aligned aligned multiple, beq_self_eq_true, Bool.true_and, Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨window valid (fun p h => (perm p h).1) off 8 fits, ?_⟩
  apply not_lazy_window
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (perm _ (caller_region_contains_offset _ valid _ (by omega))).2

theorem double_write_window {m : Arm64.Memory} {r : Region} (valid : r.Valid)
    (aligned : r.base.toNat % 8 = 0) (granted : ∀ p, r.Contains p → m.canWrite p 1 = true)
    (off : Nat) (multiple : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  have perm : ∀ p, r.Contains p → ((m.perm p).w && !(m.perm p).x) = true := by
    intro p hp
    simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm] using granted p hp
  simp only [Access.permitted, show Crypto.RISCV64.Width.double.bytes = 8 by decide,
    add_aligned aligned multiple, beq_self_eq_true, Bool.true_and, Arm64.Memory.canWrite]
  exact window valid perm off 8 fits

end Crypto.BlsFpFromBytes64.RISCV64
