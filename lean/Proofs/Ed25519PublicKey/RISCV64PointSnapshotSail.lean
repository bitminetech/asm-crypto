import Proofs.Ed25519PublicKey.RISCV64BorrowedSegments
import Proofs.SHA512Block.RISCV64BlockCoreSail
import Proofs.Ed25519PublicKey.RISCV64PointSnapshot
import Proofs.Ed25519PublicKey.SailEd25519PointAddLeftDecode
import Proofs.Ed25519PublicKey.SailEd25519PointAddRightDecode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleInputDecode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64 (FrozenRun SegmentAccess segment_sail)

private theorem snapshot_sail (s : CPU) (source : Reg) (off : Nat) (temp : source ≠ 5#5)
    (image : List (Array UInt8))
    (place : SegmentAccess image (snapshotCode source off 16) s (execute (snapshotCode source off 16) s))
    (checked : checkFragment image 0 (snapshotCode source off 16) = true)
    (valid : (image.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < image.length →
      ChunkImageDecodeAt polyInstruction decodeChunk image m n)
    (disjoint : SnapshotDisjoint s source off) {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    let after := execute (snapshotCode source off 16) s
    ∃ events out, FrozenRun 0 m s events out after ∧ StateAgrees out after ∧
      SystemRegistersAgree m out ∧ PointSnapshot s after source off 16 := by
  obtain ⟨events, out, ran, next, system⟩ := segment_sail place checked valid decode board view
  exact ⟨events, out, ran, next, system, snapshot_effect s source temp off 16 (by decide) disjoint⟩

theorem pointAddLeft_checked :
    checkFragment pointAddFirstImage 0 (snapshotCode 11#5 0 16) = true ∧
      (pointAddFirstImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem pointAddLeft_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < pointAddFirstImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk pointAddFirstImage m n := by
  apply ed25519pointaddleftDecodeAtStarts m profile
  have indexes : List.range pointAddFirstImage.length = checkedEd25519PointAddLeftStarts :=
    Option.some.inj ed25519pointaddleftDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

theorem pointAddLeft_sail (s : CPU)
    (place : SegmentAccess pointAddFirstImage (snapshotCode 11#5 0 16) s
      (execute (snapshotCode 11#5 0 16) s))
    (disjoint : SnapshotDisjoint s 11#5 0) {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    let after := execute (snapshotCode 11#5 0 16) s
    ∃ events out, FrozenRun 0 m s events out after ∧ StateAgrees out after ∧
      SystemRegistersAgree m out ∧ PointSnapshot s after 11#5 0 16 :=
  snapshot_sail s 11#5 0 (by decide) pointAddFirstImage place
    pointAddLeft_checked.1 pointAddLeft_checked.2 pointAddLeft_decode disjoint board view

theorem pointAddRight_checked :
    checkFragment pointAddSecondImage 0 (snapshotCode 12#5 128 16) = true ∧
      (pointAddSecondImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem pointAddRight_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < pointAddSecondImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk pointAddSecondImage m n := by
  apply ed25519pointaddrightDecodeAtStarts m profile
  have indexes : List.range pointAddSecondImage.length = checkedEd25519PointAddRightStarts :=
    Option.some.inj ed25519pointaddrightDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

theorem pointAddRight_sail (s : CPU)
    (place : SegmentAccess pointAddSecondImage (snapshotCode 12#5 128 16) s
      (execute (snapshotCode 12#5 128 16) s))
    (disjoint : SnapshotDisjoint s 12#5 128) {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    let after := execute (snapshotCode 12#5 128 16) s
    ∃ events out, FrozenRun 0 m s events out after ∧ StateAgrees out after ∧
      SystemRegistersAgree m out ∧ PointSnapshot s after 12#5 128 16 :=
  snapshot_sail s 12#5 128 (by decide) pointAddSecondImage place
    pointAddRight_checked.1 pointAddRight_checked.2 pointAddRight_decode disjoint board view

theorem pointDoubleInput_checked :
    checkFragment pointDoubleImage 0 (snapshotCode 11#5 0 16) = true ∧
      (pointDoubleImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem pointDoubleInput_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < pointDoubleImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk pointDoubleImage m n := by
  apply ed25519pointdoubleinputDecodeAtStarts m profile
  have indexes : List.range pointDoubleImage.length = checkedEd25519PointDoubleInputStarts :=
    Option.some.inj ed25519pointdoubleinputDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

theorem pointDoubleInput_sail (s : CPU)
    (place : SegmentAccess pointDoubleImage (snapshotCode 11#5 0 16) s
      (execute (snapshotCode 11#5 0 16) s))
    (disjoint : SnapshotDisjoint s 11#5 0) {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    let after := execute (snapshotCode 11#5 0 16) s
    ∃ events out, FrozenRun 0 m s events out after ∧ StateAgrees out after ∧
      SystemRegistersAgree m out ∧ PointSnapshot s after 11#5 0 16 :=
  snapshot_sail s 11#5 0 (by decide) pointDoubleImage place
    pointDoubleInput_checked.1 pointDoubleInput_checked.2 pointDoubleInput_decode disjoint board view

theorem pointAddLeft_borrowed (s : CPU)
    (place : SegmentAccess pointAddFirstImage (snapshotCode 11#5 0 16) s (execute (snapshotCode 11#5 0 16) s))
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (execute (snapshotCode 11#5 0 16) s) :=
  borrowedSegmentFromPermissions place pointAddLeft_checked.1 pointAddLeft_checked.2 pointAddLeft_decode rights

theorem pointAddRight_borrowed (s : CPU)
    (place : SegmentAccess pointAddSecondImage (snapshotCode 12#5 128 16) s (execute (snapshotCode 12#5 128 16) s))
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (execute (snapshotCode 12#5 128 16) s) :=
  borrowedSegmentFromPermissions place pointAddRight_checked.1 pointAddRight_checked.2 pointAddRight_decode rights

theorem pointDoubleInput_borrowed (s : CPU)
    (place : SegmentAccess pointDoubleImage (snapshotCode 11#5 0 16) s (execute (snapshotCode 11#5 0 16) s))
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (execute (snapshotCode 11#5 0 16) s) :=
  borrowedSegmentFromPermissions place pointDoubleInput_checked.1 pointDoubleInput_checked.2 pointDoubleInput_decode rights

end Crypto.Ed25519.PublicKey.RISCV64
