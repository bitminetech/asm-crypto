import Proofs.Ed25519PublicKey.RISCV64PowerLoopSail
import Proofs.Ed25519PublicKey.SailEd25519PowerEntryDecode
import Proofs.Ed25519PublicKey.SailEd25519PowerOutputDecode
import Proofs.Ed25519PublicKey.SailEd25519PowerReturnDecode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess SeedPhase)

def powerComputed (s : CPU) := powerLoop (powerEntered s) 255
def powerCopied (s : CPU) := execute powerOutputCode (powerComputed s)
def powerReturned (s : CPU) := execute powerReturnWithStatus (powerCopied s)

theorem powerEntry_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < powerEntryImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk powerEntryImage m n := by
  apply ed25519powerentryDecodeAtStarts m profile
  rw [← Option.some.inj ed25519powerentryDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem powerOutput_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < powerOutputImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk powerOutputImage m n := by
  apply ed25519poweroutputDecodeAtStarts m profile
  rw [← Option.some.inj ed25519poweroutputDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem powerReturn_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < powerReturnImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk powerReturnImage m n := by
  apply ed25519powerreturnDecodeAtStarts m profile
  rw [← Option.some.inj ed25519powerreturnDecodeStartsComplete]
  exact List.mem_range.mpr bound

structure PowerPlacement (s : CPU) where
  entry : SegmentAccess powerEntryImage powerEntryCode s (powerEntered s)
  loop : ∀ i < 255, PowerIterationPlacement (powerLoop (powerEntered s) i)
  output : SegmentAccess powerOutputImage powerOutputCode (powerComputed s) (powerCopied s)
  ret : SegmentAccess powerReturnImage powerReturnWithStatus (powerCopied s) (powerReturned s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem power_sail (s : CPU) (place : PowerPlacement s) : NativePhase s (powerReturned s) := by
  have first := SeedPhase.segment place.entry (by decide +kernel) (by decide +kernel) powerEntry_decode
  have loop : NativePhase (powerEntered s) (powerComputed s) := powerLoop_sail _ 255 place.loop
  have output := SeedPhase.segment place.output (by decide +kernel) (by decide +kernel) powerOutput_decode
  have ret := SeedPhase.segment place.ret (by decide +kernel) (by decide +kernel) powerReturn_decode
  exact (NativePhase.seed first).trans (loop.trans (NativePhase.seed (output.trans ret)))

set_option maxRecDepth 8192 in
theorem power_borrowed (s : CPU) (place : PowerPlacement s) {scope : Crypto.Baseline.BorrowScope}
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (powerReturned s) := by
  have entry : BorrowedPhase scope.protected s (powerEntered s) :=
    borrowedSegmentFromPermissions place.entry (by decide +kernel) (by decide +kernel) powerEntry_decode rights
  have rounds : BorrowedPhase scope.protected (powerEntered s) (powerComputed s) :=
    powerLoop_borrowed _ 255 place.loop (rights.preserved entry.permissions)
  have computed := entry.trans rounds
  have copy : BorrowedPhase scope.protected (powerComputed s) (powerCopied s) :=
    borrowedSegmentFromPermissions place.output (by decide +kernel) (by decide +kernel) powerOutput_decode
      (rights.preserved computed.permissions)
  have written := computed.trans copy
  have ret : BorrowedPhase scope.protected (powerCopied s) (powerReturned s) :=
    borrowedSegmentFromPermissions place.ret (by decide +kernel) (by decide +kernel) powerReturn_decode
      (rights.preserved written.permissions)
  exact written.trans ret

end Crypto.Ed25519.PublicKey.RISCV64
