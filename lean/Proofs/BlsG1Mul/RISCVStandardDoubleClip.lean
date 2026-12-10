import Proofs.BlsG1Mul.RISCVStandardDoubleView

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restricted_read8 restricted_exec restricted_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000


theorem double_scope_view (sc : BorrowScope) (s : CPU) :
    Crypto.BlsG1Double.Standard.RISCV64.scopeAt (view sc s) = Crypto.BlsG1Double.Standard.RISCV64.scopeAt s := by
  rfl

theorem double_placed_view (s : CPU) (placed : Crypto.BlsG1Double.Standard.RISCV64.Placed s s)
    (valid : ∀ r, (Crypto.BlsG1Double.Standard.RISCV64.extent s r).Valid) :
    Crypto.BlsG1Double.Standard.RISCV64.Placed (view (Crypto.BlsG1Double.Standard.RISCV64.scopeAt s) s) (view (Crypto.BlsG1Double.Standard.RISCV64.scopeAt s) s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r i hi
    change UInt8.ofBitVec ((Crypto.BlsFp6Mul.RISCV64.restrictMem (Crypto.BlsG1Double.Standard.RISCV64.scopeAt s) s.mem).read8
      (r.addr s + BitVec.ofNat 64 i)) = _
    rw [restricted_read8]
    exact placed.image r i hi
  · intro r
    have held : ∀ i < Crypto.Keccak256.byteLength r.bytes + 2,
        (Crypto.BlsG1Double.Standard.RISCV64.scopeAt s).protected (r.addr s + BitVec.ofNat 64 i) := by
      intro i hi
      exact .inl (.inl ⟨r, caller_region_contains_offset _ (valid r) i hi⟩)
    change (Crypto.BlsFp6Mul.RISCV64.restrictMem (Crypto.BlsG1Double.Standard.RISCV64.scopeAt s) s.mem).canExec
      (r.addr s) (Crypto.Keccak256.byteLength r.bytes + 2) = true
    rw [restricted_exec held]
    exact placed.exec r
  · intro r
    change (r.addr s).toNat % 2 = 0
    exact placed.even r

theorem double_view_permissions (s : CPU) :
    Crypto.HMACSHA256.RISCV64.ScopedPermissions
      (Crypto.BlsG1Double.Standard.RISCV64.scopeAt (view (Crypto.BlsG1Double.Standard.RISCV64.scopeAt s) s))
      (view (Crypto.BlsG1Double.Standard.RISCV64.scopeAt s) s).mem := by
  rw [double_scope_view, view_mem]
  exact restricted_scope _ _

#print axioms double_placed_view
#print axioms double_view_permissions
end Crypto.BlsG1Mul.Standard.RISCV64
