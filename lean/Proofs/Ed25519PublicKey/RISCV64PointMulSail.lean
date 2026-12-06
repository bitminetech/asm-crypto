import Proofs.Ed25519PublicKey.RISCV64PointMulLoop
import Proofs.Ed25519PublicKey.SailEd25519PointMulOutputDecode
import Proofs.Ed25519PublicKey.SailEd25519PointMulReturnDecode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SeedPhase SegmentAccess)

def mulComputed (s : CPU) := mulLoop (pointMulEntry s) 256
def mulCopied (s : CPU) := execute (pointOutputCode 16) (mulComputed s)
def mulReturned (s : CPU) := execute pointMulReturnCode (mulCopied s)

theorem output_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < pointOutputImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk pointOutputImage m n := by
  apply ed25519pointmuloutputDecodeAtStarts m profile
  rw [← Option.some.inj ed25519pointmuloutputDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem return_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < pointMulReturnImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk pointMulReturnImage m n := by
  apply ed25519pointmulreturnDecodeAtStarts m profile
  rw [← Option.some.inj ed25519pointmulreturnDecodeStartsComplete]
  exact List.mem_range.mpr bound

structure PointMulPlacement (s : CPU) where
  entry : SegmentAccess pointMulEntryImage pointMulEntryCode s (pointMulEntry s)
  loop : ∀ i < 256, PointMulIterationPlacement (mulLoop (pointMulEntry s) i)
  output : SegmentAccess pointOutputImage (pointOutputCode 16) (mulComputed s) (mulCopied s)
  ret : SegmentAccess pointMulReturnImage pointMulReturnCode (mulCopied s) (mulReturned s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem pointMul_sail (s : CPU) (placement : PointMulPlacement s) : NativePhase s (mulReturned s) := by
  have entry := pointMulEntry_sail s placement.entry
  have loop : NativePhase (pointMulEntry s) (mulComputed s) := mulLoop_sail _ 256 placement.loop
  have output := SeedPhase.segment placement.output (by decide +kernel) (by decide +kernel) output_decode
  have tail := SeedPhase.segment placement.ret (by decide +kernel) (by decide +kernel) return_decode
  exact entry.trans (loop.trans (NativePhase.seed (output.trans tail)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointMul_borrowed (s : CPU) (place : PointMulPlacement s) {scope : Crypto.Baseline.BorrowScope}
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (mulReturned s) := by
  have entered := pointMulEntry_borrowed s place.entry rights
  have rounds : BorrowedPhase scope.protected (pointMulEntry s) (mulComputed s) :=
    mulLoop_borrowed _ 256 place.loop (rights.preserved entered.permissions)
  have computed := entered.trans rounds
  have copy : BorrowedPhase scope.protected (mulComputed s) (mulCopied s) :=
    borrowedSegmentFromPermissions place.output (by decide +kernel) (by decide +kernel) output_decode
      (rights.preserved computed.permissions)
  have written := computed.trans copy
  have back : BorrowedPhase scope.protected (mulCopied s) (mulReturned s) :=
    borrowedSegmentFromPermissions place.ret (by decide +kernel) (by decide +kernel) return_decode
      (rights.preserved written.permissions)
  exact written.trans back

end Crypto.Ed25519.PublicKey.RISCV64
