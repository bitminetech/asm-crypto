import Proofs.Ed25519PublicKey.RISCV64BorrowedSegments
import Proofs.Ed25519PublicKey.RISCV64NativePath
import Proofs.Ed25519PublicKey.SailEd25519PointMulEntryDecode
import Proofs.SHA512Block.RISCV64SeedSailPhases

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SeedPhase SegmentAccess)

theorem entry_valid : (pointMulEntryImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem entry_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < pointMulEntryImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk pointMulEntryImage m n := by
  apply ed25519pointmulentryDecodeAtStarts m profile
  rw [← Option.some.inj ed25519pointmulentryDecodeStartsComplete]
  exact List.mem_range.mpr bound

set_option maxRecDepth 8192 in
theorem pointMulEntry_sail (s : CPU)
    (place : SegmentAccess pointMulEntryImage pointMulEntryCode s (pointMulEntry s)) :
    NativePhase s (pointMulEntry s) :=
  NativePhase.seed (SeedPhase.segment place pointMulEntry_decodes entry_valid entry_decode)

theorem pointMulEntry_borrowed (s : CPU)
    (place : SegmentAccess pointMulEntryImage pointMulEntryCode s (pointMulEntry s))
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (pointMulEntry s) :=
  borrowedSegmentFromPermissions place pointMulEntry_decodes entry_valid entry_decode rights

end Crypto.Ed25519.PublicKey.RISCV64
