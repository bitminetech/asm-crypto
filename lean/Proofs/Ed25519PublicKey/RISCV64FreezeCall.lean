import Proofs.Ed25519PublicKey.RISCV64BorrowedSegments
import Proofs.Ed25519PublicKey.RISCV64FieldSail
import Proofs.Ed25519Freeze.RISCV64Result
import Proofs.RISCV64.Generated.SailEd25519FreezeDecode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess SeedPhase)
open Crypto.Ed25519.Freeze (riscvInstructions)
open Crypto.Ed25519.Freeze.RISCV64 (program)

def freezeImage := Ed25519PublicKeyImage.RISCV64.fe_freeze
def freezeReturned (s : CPU) := execute program s

theorem freezeCall_decode (m : Machine) (n : Nat) (profile : DecodeProfile m) (bound : n < freezeImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk freezeImage m n := by
  unfold freezeImage at bound ⊢
  rw [field_freeze_image] at bound ⊢
  apply ed25519FreezeDecode m profile n
  have all : ed25519FreezeStarts = List.range riscvInstructions.length := by decide +kernel
  rw [all]
  exact List.mem_range.mpr bound

set_option maxRecDepth 8192 in
theorem freezeCall_sail (s : CPU) (placement : SegmentAccess freezeImage program s (freezeReturned s)) :
    NativePhase s (freezeReturned s) :=
  NativePhase.seed (SeedPhase.segment placement (by decide +kernel) (by decide +kernel) freezeCall_decode)

theorem freezeCall_borrowed (s : CPU) (placement : SegmentAccess freezeImage program s (freezeReturned s))
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (freezeReturned s) :=
  borrowedSegmentFromPermissions placement (by decide +kernel) (by decide +kernel) freezeCall_decode rights

end Crypto.Ed25519.PublicKey.RISCV64
