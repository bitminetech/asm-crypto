import Proofs.Ed25519PublicKey.RISCV64BorrowedSegments
import Proofs.Ed25519PublicKey.RISCV64ExpandPruneOr
import Proofs.Poly1305.RISCV64CallerFrame
import Proofs.Ed25519PublicKey.RISCV64NativePhase
import Proofs.Ed25519PublicKey.SailEd25519ClampLoadDecode
import Proofs.Ed25519PublicKey.SailEd25519ClampStoreDecode
import Proofs.Ed25519PublicKey.SailEd25519ExpandReturnDecode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SeedPhase SegmentAccess)

def expandAfterPrune (s : CPU) := execute (callerLeave 64) (runPrune s)

structure PrunePlacement (s : CPU) where
  load : SegmentAccess clampLoadImage clampLoadCode s (clampLoaded s)
  fetch : FetchPlacement (clampLoaded s).mem (clampLoaded s).pc
  opcode : ∀ j < clampOrImage.size,
    (clampLoaded s).mem.read8 ((clampLoaded s).pc + BitVec.ofNat 64 j) = clampOrImage[j]!.toBitVec
  store : SegmentAccess clampStoreImage clampStoreCode (clampMasked s) (execute clampStoreCode (clampMasked s))
  leave : SegmentAccess expandReturnImage (callerLeave 64) (runPrune s) (expandAfterPrune s)

private theorem load_checked :
    checkFragment clampLoadImage 0 clampLoadCode = true ∧
      (clampLoadImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem expandPruneLoad_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < clampLoadImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk clampLoadImage m n := by
  apply ed25519clamploadDecodeAtStarts m profile
  have indexes : List.range clampLoadImage.length = checkedEd25519ClampLoadStarts :=
    Option.some.inj ed25519clamploadDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem store_checked :
    checkFragment clampStoreImage 0 clampStoreCode = true ∧
      (clampStoreImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem expandPruneStore_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < clampStoreImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk clampStoreImage m n := by
  apply ed25519clampstoreDecodeAtStarts m profile
  have indexes : List.range clampStoreImage.length = checkedEd25519ClampStoreStarts :=
    Option.some.inj ed25519clampstoreDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem leave_checked :
    checkFragment expandReturnImage 0 (callerLeave 64) = true ∧
      (expandReturnImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem expandPruneLeave_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < expandReturnImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk expandReturnImage m n := by
  apply ed25519expandreturnDecodeAtStarts m profile
  have indexes : List.range expandReturnImage.length = checkedEd25519ExpandReturnStarts :=
    Option.some.inj ed25519expandreturnDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem clampOr_phase (s : CPU) (ready : PrunePlacement s) :
    NativePhase (clampLoaded s) (clampMasked s) := by
  intro m board view
  obtain ⟨out, path, agrees, stable⟩ := clampOr_sail (clampLoaded s) ready.fetch ready.opcode board view
  exact ⟨_, out, path, agrees, stable⟩

set_option maxRecDepth 8192 in
theorem expandPrune_sail (s : CPU) (place : PrunePlacement s) :
    NativePhase s (expandAfterPrune s) := by
  have prepare : NativePhase s (clampLoaded s) :=
    NativePhase.seed (SeedPhase.segment place.load load_checked.1 load_checked.2 expandPruneLoad_decode)
  have store : NativePhase (clampMasked s) (runPrune s) := by
    rw [runPrune_split]
    exact NativePhase.seed (SeedPhase.segment place.store store_checked.1 store_checked.2 expandPruneStore_decode)
  have leave : NativePhase (runPrune s) (expandAfterPrune s) :=
    NativePhase.seed (SeedPhase.segment place.leave leave_checked.1 leave_checked.2 expandPruneLeave_decode)
  exact prepare.trans ((clampOr_phase s place).trans (store.trans leave))

set_option maxRecDepth 8192 in
theorem expandPrune_borrowed (s : CPU) (place : PrunePlacement s) {scope : Crypto.Baseline.BorrowScope}
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (expandAfterPrune s) := by
  have prepare : BorrowedPhase scope.protected s (clampLoaded s) :=
    borrowedSegmentFromPermissions place.load load_checked.1 load_checked.2 expandPruneLoad_decode rights
  have applyMask : BorrowedPhase scope.protected (clampLoaded s) (clampMasked s) :=
    ⟨_, clampOr_borrowed place.fetch place.opcode (rights.preserved prepare.permissions)⟩
  have prepared := prepare.trans applyMask
  have store : BorrowedPhase scope.protected (clampMasked s) (runPrune s) := by
    rw [runPrune_split]
    exact borrowedSegmentFromPermissions place.store store_checked.1 store_checked.2 expandPruneStore_decode
      (rights.preserved prepared.permissions)
  have stored := prepared.trans store
  have leave : BorrowedPhase scope.protected (runPrune s) (expandAfterPrune s) :=
    borrowedSegmentFromPermissions place.leave leave_checked.1 leave_checked.2 expandPruneLeave_decode
      (rights.preserved stored.permissions)
  exact stored.trans leave

end Crypto.Ed25519.PublicKey.RISCV64
