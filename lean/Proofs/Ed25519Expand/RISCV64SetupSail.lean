import Proofs.Ed25519PublicKey.RISCV64BorrowedSegments
import Proofs.Ed25519Expand.RISCV64Setup
import Proofs.SHA512Block.RISCV64SeedSailPhases
import Proofs.Ed25519PublicKey.SailEd25519ExpandSaveDecode
import Proofs.Ed25519Expand.SailEd25519ExpandHeaderABIDecode
import Proofs.Ed25519Expand.SailEd25519ExpandCopyABIDecode
import Proofs.Ed25519PublicKey.SailEd25519ExpandCallDecode

namespace Crypto.Ed25519.Expand.RISCV64

open Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SeedPhase SegmentAccess)

structure ExpandSetupPlacement (s : CPU) where
  save : SegmentAccess expandSaveImage (callerEnter 64) s (expandSave s)
  header : SegmentAccess expandHeaderImage expandHeader (expandSave s) (expandHeaderRun (expandSave s))
  copy : SegmentAccess expandCopyImage expandCopy (expandHeaderRun (expandSave s)) (expandCopied (expandSave s))
  call : SegmentAccess expandCallImage expandCall (expandCopied (expandSave s)) (expandHashEntry (expandSave s))

private theorem save_checked :
    checkFragment expandSaveImage 0 (callerEnter 64) = true ∧
      (expandSaveImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem expandSave_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < expandSaveImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk expandSaveImage m n := by
  apply ed25519expandsaveDecodeAtStarts m profile
  have indexes : List.range expandSaveImage.length = checkedEd25519ExpandSaveStarts :=
    Option.some.inj ed25519expandsaveDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem header_checked :
    checkFragment expandHeaderImage 0 expandHeader = true ∧
      (expandHeaderImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem expandHeader_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < expandHeaderImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk expandHeaderImage m n := by
  apply ed25519expandheaderabiDecodeAtStarts m profile
  have indexes : List.range expandHeaderImage.length = checkedEd25519ExpandHeaderABIStarts :=
    Option.some.inj ed25519expandheaderabiDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem copy_checked :
    checkFragment expandCopyImage 0 expandCopy = true ∧
      (expandCopyImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem expandCopy_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < expandCopyImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk expandCopyImage m n := by
  apply ed25519expandcopyabiDecodeAtStarts m profile
  have indexes : List.range expandCopyImage.length = checkedEd25519ExpandCopyABIStarts :=
    Option.some.inj ed25519expandcopyabiDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem call_checked :
    checkFragment expandCallImage 0 expandCall = true ∧
      (expandCallImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem expandCall_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < expandCallImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk expandCallImage m n := by
  apply ed25519expandcallDecodeAtStarts m profile
  have indexes : List.range expandCallImage.length = checkedEd25519ExpandCallStarts :=
    Option.some.inj ed25519expandcallDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

set_option maxRecDepth 8192 in
theorem expandSetup_sail (s : CPU) (place : ExpandSetupPlacement s) :
    SeedPhase s (expandHashEntry (expandSave s)) :=
  (SeedPhase.segment place.save save_checked.1 save_checked.2 expandSave_decode).trans
    ((SeedPhase.segment place.header header_checked.1 header_checked.2 expandHeader_decode).trans
    ((SeedPhase.segment place.copy copy_checked.1 copy_checked.2 expandCopy_decode).trans
    (SeedPhase.segment place.call call_checked.1 call_checked.2 expandCall_decode)))

set_option maxRecDepth 8192 in
theorem expandSetup_borrowed (s : CPU) (place : ExpandSetupPlacement s) {scope : Crypto.Baseline.BorrowScope}
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (expandHashEntry (expandSave s)) := by
  have save : BorrowedPhase scope.protected s (expandSave s) :=
    borrowedSegmentFromPermissions place.save save_checked.1 save_checked.2 expandSave_decode rights
  have header : BorrowedPhase scope.protected (expandSave s) (expandHeaderRun (expandSave s)) :=
    borrowedSegmentFromPermissions place.header header_checked.1 header_checked.2 expandHeader_decode
      (rights.preserved save.permissions)
  have initial := save.trans header
  have copy : BorrowedPhase scope.protected (expandHeaderRun (expandSave s)) (expandCopied (expandSave s)) :=
    borrowedSegmentFromPermissions place.copy copy_checked.1 copy_checked.2 expandCopy_decode
      (rights.preserved initial.permissions)
  have copied := initial.trans copy
  have call : BorrowedPhase scope.protected (expandCopied (expandSave s)) (expandHashEntry (expandSave s)) :=
    borrowedSegmentFromPermissions place.call call_checked.1 call_checked.2 expandCall_decode
      (rights.preserved copied.permissions)
  exact copied.trans call

end Crypto.Ed25519.Expand.RISCV64
