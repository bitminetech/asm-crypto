import Proofs.Ed25519PublicKey.RISCV64BorrowedSegments
import Proofs.Ed25519PublicKey.RISCV64PointMaskShift
import Proofs.Ed25519PublicKey.RISCV64PointSelectSail
import Proofs.Ed25519PublicKey.SailEd25519PointMaskLoadDecode
import Proofs.Ed25519PublicKey.SailEd25519PointMaskTailDecode
import Proofs.SHA512Block.RISCV64BlockCoreSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.SHA512Block.RISCV64 (SegmentAccess segment_sail)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort

theorem maskLoad_checked :
    checkFragment maskLoadImage 0 maskLoadCode = true ∧
      (maskLoadImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem maskLoad_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < maskLoadImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk maskLoadImage m n := by
  apply ed25519pointmaskloadDecodeAtStarts m profile
  have indexes : List.range maskLoadImage.length = checkedEd25519PointMaskLoadStarts :=
    Option.some.inj ed25519pointmaskloadDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

theorem maskTail_checked :
    checkFragment maskTailImage 0 maskTailCode = true ∧
      (maskTailImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem maskTail_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < maskTailImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk maskTailImage m n := by
  apply ed25519pointmasktailDecodeAtStarts m profile
  have indexes : List.range maskTailImage.length = checkedEd25519PointMaskTailStarts :=
    Option.some.inj ed25519pointmasktailDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

structure PointMaskPlacement (s : CPU) where
  load : SegmentAccess maskLoadImage maskLoadCode s (maskLoaded s)
  shift : FetchPlacement (maskLoaded s).mem (maskLoaded s).pc
  shiftCode : ∀ j < maskShiftImage.size,
    (maskLoaded s).mem.read8 ((maskLoaded s).pc + BitVec.ofNat 64 j) = maskShiftImage[j]!.toBitVec
  tail : SegmentAccess maskTailImage maskTailCode (maskShifted s) (execute maskTailCode (maskShifted s))

set_option maxRecDepth 8192 in
theorem pointMask_sail (s : CPU) (place : PointMaskPlacement s)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events out, PointPath 0 m s events out (maskRun s) ∧ StateAgrees out (maskRun s) ∧
      SystemRegistersAgree m out ∧ PointMaskResult s (maskRun s) := by
  obtain ⟨front, a, first, start, before⟩ :=
    segment_sail place.load maskLoad_checked.1 maskLoad_checked.2 maskLoad_decode board view
  obtain ⟨b, shift, mid, through⟩ :=
    maskShift_sail (maskLoaded s) place.shift place.shiftCode (board.of_system before) start
  have throughShift := before.trans through
  obtain ⟨tail, out, finish, agrees, system⟩ :=
    segment_sail place.tail maskTail_checked.1 maskTail_checked.2 maskTail_decode
      (board.of_system throughShift) mid
  refine ⟨front ++ ([[.fetch (maskLoaded s).pc 4]] ++ tail), out, ?_, ?_, throughShift.trans system, pointMask_effect s⟩
  · rw [maskRun_split]
    exact (frozen_toPointPath first).append (shift.append (frozen_toPointPath finish))
  · rw [maskRun_split]
    exact agrees

set_option maxRecDepth 8192 in
theorem pointMask_borrowed (s : CPU) (place : PointMaskPlacement s)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (maskRun s) := by
  have load : BorrowedPhase scope.protected s (maskLoaded s) :=
    borrowedSegmentFromPermissions place.load maskLoad_checked.1 maskLoad_checked.2 maskLoad_decode rights
  have shift : BorrowedPhase scope.protected (maskLoaded s) (maskShifted s) :=
    ⟨_, maskShift_borrowed _ place.shift place.shiftCode (rights.preserved load.permissions)⟩
  have loaded := load.trans shift
  rw [maskRun_split]
  exact loaded.trans (borrowedSegmentFromPermissions place.tail maskTail_checked.1 maskTail_checked.2 maskTail_decode
    (rights.preserved loaded.permissions))

end Crypto.Ed25519.PublicKey.RISCV64
