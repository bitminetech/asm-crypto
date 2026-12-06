import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64SeedSailPhases
import Proofs.SHA512Block.RISCV64SeedDigest
import Proofs.SHA512Block.SailSHA512SeedDigestLoadDecode
import Proofs.SHA512Block.SailSHA512SeedDigestByteDecode
import Proofs.SHA512Block.SailSHA512SeedDigestAdvanceDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort

private theorem digestLoad_checked :
    checkFragment digestLoadImage 0 digestLoad = true ∧
      (digestLoadImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem digestLoad_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < digestLoadImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk digestLoadImage m n := by
  apply sha512seeddigestloadDecodeAtStarts m profile
  have indexes : List.range digestLoadImage.length = checkedSHA512SeedDigestLoadStarts :=
    Option.some.inj sha512seeddigestloadDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem digestLoad_phase (s : CPU)
    (ready : SegmentAccess digestLoadImage digestLoad s (execute digestLoad s)) :
    SeedPhase s (execute digestLoad s) :=
  SeedPhase.segment ready digestLoad_checked.1 digestLoad_checked.2 digestLoad_decode

private theorem digestByte_checked :
    checkFragment digestByteImage 0 digestByte = true ∧
      (digestByteImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem digestByte_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < digestByteImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk digestByteImage m n := by
  apply sha512seeddigestbyteDecodeAtStarts m profile
  have indexes : List.range digestByteImage.length = checkedSHA512SeedDigestByteStarts :=
    Option.some.inj sha512seeddigestbyteDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem digestByte_phase (s : CPU)
    (ready : SegmentAccess digestByteImage digestByte s (execute digestByte s)) :
    SeedPhase s (execute digestByte s) :=
  SeedPhase.segment ready digestByte_checked.1 digestByte_checked.2 digestByte_decode

private theorem digestAdvance_checked :
    checkFragment digestAdvanceImage 0 digestAdvance = true ∧
      (digestAdvanceImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem digestAdvance_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < digestAdvanceImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk digestAdvanceImage m n := by
  apply sha512seeddigestadvanceDecodeAtStarts m profile
  have indexes : List.range digestAdvanceImage.length = checkedSHA512SeedDigestAdvanceStarts :=
    Option.some.inj sha512seeddigestadvanceDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem digestAdvance_phase (s : CPU)
    (ready : SegmentAccess digestAdvanceImage digestAdvance s (execute digestAdvance s)) :
    SeedPhase s (execute digestAdvance s) :=
  SeedPhase.segment ready digestAdvance_checked.1 digestAdvance_checked.2 digestAdvance_decode


structure DigestWordPlacement (s : CPU) where
  load : SegmentAccess digestLoadImage digestLoad s (execute digestLoad s)
  byte : ∀ i : Fin 8,
    let here := digestWordRun (execute digestLoad s) i.val
    SegmentAccess digestByteImage digestByte here (execute digestByte here)
  advance : let here := digestWordRun (execute digestLoad s) 8
    SegmentAccess digestAdvanceImage digestAdvance here (execute digestAdvance here)

theorem digestWord_sail (s : CPU) (place : DigestWordPlacement s) : SeedPhase s (emitDigestWord s) := by
  have load := digestLoad_phase s place.load
  have octets : SeedPhase (execute digestLoad s) (digestWordRun (execute digestLoad s) 8) :=
    SeedPhase.loop 8 (digestWordRun (execute digestLoad s)) (fun i => digestByte_phase _ (place.byte i))
  have done := digestAdvance_phase (digestWordRun (execute digestLoad s) 8) place.advance
  exact load.trans (octets.trans done)

structure DigestPlacement (s : CPU) where
  word : ∀ i : Fin 8, DigestWordPlacement (emitDigest s i.val)

theorem digest_sail (s : CPU) (place : DigestPlacement s) : SeedPhase s (emitDigest s 8) :=
  SeedPhase.loop 8 (emitDigest s) (fun i => digestWord_sail _ (place.word i))

private theorem digestLoad_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU)
    (ready : SegmentAccess digestLoadImage digestLoad s (execute digestLoad s)) :
    ScopedSeedPhase scope s (execute digestLoad s) :=
  ScopedSeedPhase.segment ready digestLoad_checked.1 digestLoad_checked.2 digestLoad_decode

private theorem digestByte_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU)
    (ready : SegmentAccess digestByteImage digestByte s (execute digestByte s)) :
    ScopedSeedPhase scope s (execute digestByte s) :=
  ScopedSeedPhase.segment ready digestByte_checked.1 digestByte_checked.2 digestByte_decode

private theorem digestAdvance_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU)
    (ready : SegmentAccess digestAdvanceImage digestAdvance s (execute digestAdvance s)) :
    ScopedSeedPhase scope s (execute digestAdvance s) :=
  ScopedSeedPhase.segment ready digestAdvance_checked.1 digestAdvance_checked.2 digestAdvance_decode

theorem digestWord_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (place : DigestWordPlacement s) : ScopedSeedPhase scope s (emitDigestWord s) := by
  have load := digestLoad_borrowed (scope := scope) s place.load
  have octets : ScopedSeedPhase scope (execute digestLoad s) (digestWordRun (execute digestLoad s) 8) :=
    ScopedSeedPhase.loop 8 (digestWordRun (execute digestLoad s)) (fun i => digestByte_borrowed (scope := scope) _ (place.byte i))
  have done := digestAdvance_borrowed (scope := scope) (digestWordRun (execute digestLoad s) 8) place.advance
  exact load.trans (octets.trans done)

theorem digest_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (place : DigestPlacement s) : ScopedSeedPhase scope s (emitDigest s 8) :=
  ScopedSeedPhase.loop 8 (emitDigest s) (fun i => digestWord_borrowed _ (place.word i))

end Crypto.SHA512Block.RISCV64
