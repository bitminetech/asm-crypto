import Proofs.SHA512Block.RISCV64ScheduleLoop

namespace Crypto.SHA512Block

open Crypto.SHA512Block.RISCV64 (extendMemorySchedule scheduleValue)
open Crypto.ARM64.Imported (write64_cells_outside)

theorem extendMemorySchedule_outside (m : Arm64.Memory) (base : BitVec 64)
    (n : Nat) (fit : 8 * n < 2^64) (p : BitVec 64) (outside : 8 * n ≤ (p - base).toNat) :
    (extendMemorySchedule n m base).cells p = m.cells p := by
  induction n generalizing m base with
  | zero => rfl
  | succ n ih =>
    have first : 8 ≤ (p - base).toNat := by omega
    have displacement : (p - (base + 8#64)).toNat = (p - base).toNat - 8 := by
      rw [← BitVec.sub_sub]
      exact BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact first)
    have tail : 8 * n ≤ (p - (base + 8#64)).toNat := by rw [displacement]; omega
    rw [extendMemorySchedule, ih _ _ (by omega) tail]
    exact write64_cells_outside _ _ _ _ first

theorem extendMemorySchedule_read (n : Nat) (m : Arm64.Memory) (base p : BitVec 64) (width : Nat)
    (permitted : m.canRead p width = true) : (extendMemorySchedule n m base).canRead p width = true := by
  induction n generalizing m base with
  | zero => exact permitted
  | succ n ih =>
    exact ih _ _ (Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _ permitted)

theorem extendMemorySchedule_write (n : Nat) (m : Arm64.Memory) (base p : BitVec 64) (width : Nat)
    (permitted : m.canWrite p width = true) : (extendMemorySchedule n m base).canWrite p width = true := by
  induction n generalizing m base with
  | zero => exact permitted
  | succ n ih =>
    apply ih
    rwa [Crypto.ARM64.Imported.canWrite_write64]

end Crypto.SHA512Block
