import Proofs.Ed25519PublicKey.RISCV64PointCoreCall
import Proofs.Ed25519PublicKey.RISCV64NativePhase
import Proofs.Ed25519PublicKey.SailEd25519PointAddSaveDecode
import Proofs.Ed25519PublicKey.SailEd25519PointAddTargetDecode
import Proofs.Ed25519PublicKey.SailEd25519PointAddReturnDecode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleSaveDecode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleTargetDecode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleReturnDecode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess SeedPhase FrozenRun)

structure PointCorePlacement (f : PointOperation) (s : CPU) where
  save : SegmentAccess f.firstImage f.saveCode s (pointSaved f s)
  target : SegmentAccess f.targetImage pointTargetCode (pointSaved f s) (pointDestination f s)
  first : SegmentAccess (if f.callCount = 18 then pointAddFirstImage else pointDoubleImage)
    (snapshotCode 11#5 0 16) (pointDestination f s) (pointLeft f s)
  second : f = .addition →
    SegmentAccess pointAddSecondImage (snapshotCode 12#5 128 16) (pointLeft f s) (pointOperands f s)
  body : FieldCallsPlacement f (pointOperands f s)
  ret : SegmentAccess f.returnImage f.returnCode (pointWorked f s) (pointReturned f s)

theorem save_checked (f : PointOperation) :
    checkFragment f.firstImage 0 f.saveCode = true ∧
      (f.firstImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  cases f <;> decide +kernel

theorem save_decode (f : PointOperation) (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < f.firstImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk f.firstImage m n := by
  cases f
  · apply ed25519pointaddsaveDecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddsaveDecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublesaveDecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublesaveDecodeStartsComplete]
    exact List.mem_range.mpr bound

theorem target_checked (f : PointOperation) :
    checkFragment f.targetImage 0 pointTargetCode = true ∧
      (f.targetImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  cases f <;> decide +kernel

theorem target_decode (f : PointOperation) (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < f.targetImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk f.targetImage m n := by
  cases f
  · apply ed25519pointaddtargetDecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddtargetDecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoubletargetDecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoubletargetDecodeStartsComplete]
    exact List.mem_range.mpr bound

theorem ret_checked (f : PointOperation) :
    checkFragment f.returnImage 0 f.returnCode = true ∧
      (f.returnImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  cases f <;> decide +kernel

theorem ret_decode (f : PointOperation) (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < f.returnImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk f.returnImage m n := by
  cases f
  · apply ed25519pointaddreturnDecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddreturnDecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublereturnDecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublereturnDecodeStartsComplete]
    exact List.mem_range.mpr bound

private theorem frozenPhase (s t : CPU)
    (checked : ∀ m, ScalarBoard m → StateAgrees m s →
      ∃ events out, FrozenRun 0 m s events out t ∧ StateAgrees out t ∧ SystemRegistersAgree m out) :
    NativePhase s t := by
  intro m board view
  obtain ⟨events, out, path, agrees, system⟩ := checked m board view
  exact ⟨events, out, point_toNativePath (frozen_toPointPath path), agrees, system⟩

private theorem snapshots (f : PointOperation) (s : CPU) (inv : PointCoreInput f s)
    (place : PointCorePlacement f s) : NativePhase (pointDestination f s) (pointOperands f s) := by
  cases f
  · have left : NativePhase (pointDestination .addition s) (pointLeft .addition s) := by
      apply frozenPhase
      intro m board view
      obtain ⟨events, out, path, agrees, state, _⟩ := pointAddLeft_sail _ place.first inv.left board view
      exact ⟨events, out, path, agrees, state⟩
    have right : NativePhase (pointLeft .addition s) (pointOperands .addition s) := by
      apply frozenPhase
      intro m board view
      obtain ⟨events, out, path, agrees, state, _⟩ := pointAddRight_sail _ (place.second rfl) (inv.right rfl) board view
      exact ⟨events, out, path, agrees, state⟩
    exact left.trans right
  · apply frozenPhase
    intro m board view
    obtain ⟨events, out, path, agrees, state, _⟩ := pointDoubleInput_sail _ place.first inv.left board view
    exact ⟨events, out, path, agrees, state⟩

set_option maxRecDepth 16384 in
theorem pointCore_sail (f : PointOperation) (s : CPU) (inv : PointCoreInput f s)
    (place : PointCorePlacement f s) : NativePhase s (pointReturned f s) := by
  have entry : NativePhase s (pointSaved f s) :=
    NativePhase.seed (SeedPhase.segment place.save (save_checked f).1 (save_checked f).2 (save_decode f))
  have target : NativePhase (pointSaved f s) (pointDestination f s) :=
    NativePhase.seed (SeedPhase.segment place.target (target_checked f).1 (target_checked f).2 (target_decode f))
  have restore : NativePhase (pointWorked f s) (pointReturned f s) :=
    NativePhase.seed (SeedPhase.segment place.ret (ret_checked f).1 (ret_checked f).2 (ret_decode f))
  exact entry.trans (target.trans ((snapshots f s inv place).trans ((fieldCalls_sail f _ place.body).trans restore)))

private theorem snapshots_borrowed (f : PointOperation) (s : CPU)
    (place : PointCorePlacement f s) {scope : Crypto.Baseline.BorrowScope}
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope (pointDestination f s).mem) :
    BorrowedPhase scope.protected (pointDestination f s) (pointOperands f s) := by
  cases f
  · have left : BorrowedPhase scope.protected (pointDestination .addition s) (pointLeft .addition s) :=
      pointAddLeft_borrowed _ place.first rights
    exact left.trans (pointAddRight_borrowed _ (place.second rfl) (rights.preserved left.permissions))
  · exact pointDoubleInput_borrowed _ place.first rights

set_option maxRecDepth 16384 in
theorem pointCore_borrowed (f : PointOperation) (s : CPU) (place : PointCorePlacement f s)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (pointReturned f s) := by
  have entry : BorrowedPhase scope.protected s (pointSaved f s) :=
    borrowedSegmentFromPermissions place.save (save_checked f).1 (save_checked f).2 (save_decode f) rights
  have target : BorrowedPhase scope.protected (pointSaved f s) (pointDestination f s) :=
    borrowedSegmentFromPermissions place.target (target_checked f).1 (target_checked f).2 (target_decode f)
      (rights.preserved entry.permissions)
  have entered := entry.trans target
  have captured := entered.trans (snapshots_borrowed f s place (rights.preserved entered.permissions))
  have worked := captured.trans (fieldCalls_borrowed f _ place.body (rights.preserved captured.permissions))
  have restore : BorrowedPhase scope.protected (pointWorked f s) (pointReturned f s) :=
    borrowedSegmentFromPermissions place.ret (ret_checked f).1 (ret_checked f).2 (ret_decode f)
      (rights.preserved worked.permissions)
  exact worked.trans restore

end Crypto.Ed25519.PublicKey.RISCV64
