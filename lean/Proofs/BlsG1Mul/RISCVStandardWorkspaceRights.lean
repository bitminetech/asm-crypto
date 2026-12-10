import Proofs.BlsG1Mul.RISCVStandardWorkspace
import Proofs.BlsG1Mul.RISCVStandardSelectReplay

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice_inside)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

structure WorkspaceRights (s : CPU) : Prop where
  valid : (activeStack s).Valid
  readable : ∀ p, (activeStack s).Contains p → s.mem.canRead p 1 = true
  writable : ∀ p, (activeStack s).Contains p → s.mem.canWrite p 1 = true

theorem acc_inside (s : CPU) (valid : (activeStack s).Valid) :
    ∀ p, (accumulator s).Contains p → (activeStack s).Contains p := by
  rw [acc_slice]
  exact slice_inside _ _ _ valid (by change _ ≤ 2048; decide) (by decide)

theorem addend_inside (s : CPU) (valid : (activeStack s).Valid) :
    ∀ p, (addend s).Contains p → (activeStack s).Contains p := by
  rw [addend_slice]
  exact slice_inside _ _ _ valid (by change _ ≤ 2048; decide) (by decide)

theorem temporary_inside (s : CPU) (valid : (activeStack s).Valid) :
    ∀ p, (temporary s).Contains p → (activeStack s).Contains p := by
  rw [temporary_slice]
  exact slice_inside _ _ _ valid (by change _ ≤ 2048; decide) (by decide)

theorem double_stack_inside (s : CPU) (valid : (activeStack s).Valid) :
    ∀ p, (doubleStack s).Contains p → (activeStack s).Contains p := by
  rw [double_stack_slice]
  exact slice_inside _ _ _ valid (by change _ ≤ 2048; decide) (by decide)

theorem add_stack_inside (s : CPU) (valid : (activeStack s).Valid) :
    ∀ p, (addStack s).Contains p → (activeStack s).Contains p := by
  rw [add_stack_slice]
  exact slice_inside _ _ _ valid (by change _ ≤ 2048; decide) (by decide)

theorem region_windows (s : CPU) (w : WorkspaceRights s) (r : Region)
    (valid : r.Valid) (inside : ∀ p, r.Contains p → (activeStack s).Contains p)
    (aligned : r.base.toNat % 8 = 0) :
    Crypto.BlsG1Double.Standard.RISCV64.ReadWindow r s.mem ∧
    Crypto.BlsG1Double.Standard.RISCV64.WriteWindow r s.mem := by
  constructor <;> intro i ai fits
  · have hr := Crypto.ARM64.Imported.caller_region_read s.mem r valid
      (fun p hp => w.readable p (inside p hp)) i 8 fits
    have hn : (r.base.toNat + i) % 8 = 0 := by omega
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, hn] using hr
  · have hw := Crypto.ARM64.Imported.caller_region_write s.mem r valid
      (fun p hp => w.writable p (inside p hp)) i 8 fits
    have hn : (r.base.toNat + i) % 8 = 0 := by omega
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, hn] using hw

#print axioms region_windows
#print axioms acc_inside
end Crypto.BlsG1Mul.Standard.RISCV64
