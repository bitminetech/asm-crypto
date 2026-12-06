import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64SeedFinalSail
import Proofs.SHA512Block.RISCV64SeedDigestSail
import Proofs.SHA512Block.SailSHA512SeedEnterCompressorDecode
import Proofs.SHA512Block.SailSHA512SeedDigestResetDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Reference.SHA512Block (hashSeed seedBlock initial)

def seedCompressorEntry (s : CPU) := execute enterSeedCompressor (seedFinalPrepared s)
def seedCompressorReturn (s : CPU) := runOneBlock (seedCompressorEntry s)
def seedDigestEntry (s : CPU) := execute digestReset (seedCompressorReturn s)
def seedFinalBody (s : CPU) := emitDigest (seedDigestEntry s) 8

structure SeedFinalizePlacement (s : CPU) where
  prepare : SeedFinalPlacement s
  call : Part enterSeedCompressorImage enterSeedCompressor (seedFinalPrepared s)
  compress : OneBlockPlacement (seedCompressorEntry s)
  reset : Part digestResetImage digestReset (seedCompressorReturn s)
  emit : DigestPlacement (seedDigestEntry s)

private theorem call_checked :
    checkFragment enterSeedCompressorImage 0 enterSeedCompressor = true ∧
      (enterSeedCompressorImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem seedCompressCall_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < enterSeedCompressorImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk enterSeedCompressorImage m n := by
  apply sha512seedentercompressorDecodeAtStarts m profile
  have indexes : List.range enterSeedCompressorImage.length = checkedSHA512SeedEnterCompressorStarts :=
    Option.some.inj sha512seedentercompressorDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem reset_checked :
    checkFragment digestResetImage 0 digestReset = true ∧
      (digestResetImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem digestReset_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < digestResetImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk digestResetImage m n := by
  apply sha512seeddigestresetDecodeAtStarts m profile
  have indexes : List.range digestResetImage.length = checkedSHA512SeedDigestResetStarts :=
    Option.some.inj sha512seeddigestresetDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem compress_phase (s : CPU) (seed : Vector UInt8 32)
    (input : OneBlockInput (seedCompressorEntry s) (seedBlock seed))
    (place : OneBlockPlacement (seedCompressorEntry s)) :
    SeedPhase (seedCompressorEntry s) (seedCompressorReturn s) := by
  intro m board view
  obtain ⟨events, out, ran, agrees, system, _⟩ := runOneBlock_sail _ _ input place board view
  exact ⟨events, out, ran.toSeedRun, agrees, system⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem seedFinalBody_sail (s : CPU) (seed : Vector UInt8 32)
    (input : OneBlockInput (seedCompressorEntry s) (seedBlock seed))
    (place : SeedFinalizePlacement s) :
    SeedPhase s (seedFinalBody s) :=
  (seedFinalPrepare_sail s place.prepare).trans
    ((SeedPhase.segment place.call call_checked.1 call_checked.2 seedCompressCall_decode).trans
    ((compress_phase s seed input place.compress).trans
    ((SeedPhase.segment place.reset reset_checked.1 reset_checked.2 digestReset_decode).trans
    (digest_sail _ place.emit))))

set_option maxRecDepth 8192 in
theorem seedFinalBody_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (seed : Vector UInt8 32)
    (input : OneBlockInput (seedCompressorEntry s) (seedBlock seed))
    (place : SeedFinalizePlacement s) :
    ScopedSeedPhase scope s (seedFinalBody s) :=
  (seedFinalPrepare_borrowed s place.prepare).trans
    ((ScopedSeedPhase.segment place.call call_checked.1 call_checked.2 seedCompressCall_decode).trans
    ((runOneBlock_borrowed _ (seedBlock seed) input place.compress).trans
    ((ScopedSeedPhase.segment place.reset reset_checked.1 reset_checked.2 digestReset_decode).trans
    (digest_borrowed _ place.emit))))

end Crypto.SHA512Block.RISCV64
