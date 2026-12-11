import Proofs.SHA512Update.RISCV64UnalignedSail
import Proofs.SHA512Blocks.RISCV64UpdateTail

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.SHA512Block.RISCV64 (SegmentAccess ScopedSeedPhase)

structure UnalignedPlacement (s : CPU) : Prop where
  byte : ∀ i < 128, SegmentAccess unalignedByteImage unalignedByte
    (unalignedPrefix s i) (execute unalignedByte (unalignedPrefix s i))

theorem unaligned_prefix_borrowed {scope : BorrowScope} {s : CPU}
    (placed : UnalignedPlacement s) (n : Nat) (bound : n ≤ 128) :
    ScopedSeedPhase scope s (unalignedPrefix s n) := by
  induction n with
  | zero => exact .refl scope _
  | succ i ih =>
    exact (ih (by omega)).trans (ScopedSeedPhase.segment (placed.byte i (by omega))
      unaligned_checked.1 unaligned_checked.2 unalignedByte_decode)

end Crypto.SHA512Update.RISCV64
