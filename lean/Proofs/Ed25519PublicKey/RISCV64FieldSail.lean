import Proofs.Ed25519PublicKey.RISCV64BorrowedSegments
import Proofs.Ed25519PublicKey.RISCV64FieldSerial
import Proofs.Ed25519PublicKey.RISCV64NativePhase
import Proofs.Ed25519PublicKey.LeafImages
import Proofs.RISCV64.Generated.SailX25519AddDecode
import Proofs.RISCV64.Generated.SailCurve25519SubDecode
import Proofs.RISCV64.Generated.SailX25519MulDecode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64 (SegmentAccess SeedPhase)

set_option maxRecDepth 16384 in
private theorem imagesChecked (op : FieldOperation) :
    checkFragment op.image 0 op.program = true ∧
      (op.image.all fun parcel => (decodeChunk parcel).any validPoly) = true := by
  cases op <;> decide +kernel

private theorem certifyAdd (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (inside : n < Crypto.X25519.Add.riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk Crypto.X25519.Add.riscvInstructions m n := by
  have total : x25519AddStarts0 ++ x25519AddStarts1 ++ x25519AddStarts2 =
      List.range Crypto.X25519.Add.riscvInstructions.length := by decide +kernel
  have chosen : n ∈ x25519AddStarts0 ++ x25519AddStarts1 ++ x25519AddStarts2 :=
    total ▸ List.mem_range.mpr inside
  rcases List.mem_append.mp chosen with first | tail
  · rcases List.mem_append.mp first with a | b
    · exact x25519AddDecodePart0 m profile _ a
    · exact x25519AddDecodePart1 m profile _ b
  · exact x25519AddDecodePart2 m profile _ tail

private theorem certifySub (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (inside : n < Crypto.Curve25519Sub.RISCV64.instructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk Crypto.Curve25519Sub.RISCV64.instructions m n := by
  have total : curve25519SubStarts0 ++ curve25519SubStarts1 ++ curve25519SubStarts2 =
      List.range Crypto.Curve25519Sub.RISCV64.instructions.length := by decide +kernel
  have chosen : n ∈ curve25519SubStarts0 ++ curve25519SubStarts1 ++ curve25519SubStarts2 :=
    total ▸ List.mem_range.mpr inside
  rcases List.mem_append.mp chosen with first | tail
  · rcases List.mem_append.mp first with a | b
    · exact curve25519SubDecodePart0 m profile _ a
    · exact curve25519SubDecodePart1 m profile _ b
  · exact curve25519SubDecodePart2 m profile _ tail

private theorem fieldDecode (op : FieldOperation) (m : Machine) (n : Nat)
    (profile : DecodeProfile m) (inside : n < op.image.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk op.image m n := by
  cases op
  · change ChunkImageDecodeAt polyInstruction decodeChunk Ed25519PublicKeyImage.RISCV64.fe_add m n
    rw [field_add_image]
    exact certifyAdd m n profile (by simpa only [FieldOperation.image, field_add_image] using inside)
  · change ChunkImageDecodeAt polyInstruction decodeChunk Ed25519PublicKeyImage.RISCV64.fe_sub m n
    rw [field_sub_image]
    exact certifySub m n profile (by simpa only [FieldOperation.image, field_sub_image] using inside)
  · change ChunkImageDecodeAt polyInstruction decodeChunk Ed25519PublicKeyImage.RISCV64.fe_mul m n
    rw [field_mul_image]
    exact x25519MulDecode m n profile (by simpa only [FieldOperation.image, field_mul_image] using inside)

theorem field_sail (op : FieldOperation) (s : CPU)
    (placement : SegmentAccess op.image op.program s (execute op.program s)) :
    NativePhase s (execute op.program s) :=
  NativePhase.seed (SeedPhase.segment placement (imagesChecked op).1 (imagesChecked op).2 (fieldDecode op))

theorem field_borrowed (op : FieldOperation) (s : CPU)
    (placement : SegmentAccess op.image op.program s (execute op.program s))
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (execute op.program s) :=
  borrowedSegmentFromPermissions placement (imagesChecked op).1 (imagesChecked op).2 (fieldDecode op) rights

theorem field_borrowedObserved (op : FieldOperation) (s : CPU)
    (placement : SegmentAccess op.image op.program s (execute op.program s))
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode op.program s) (execute op.program s) :=
  borrowedSegment_observed placement (imagesChecked op).1 (imagesChecked op).2 (fieldDecode op) rights


end Crypto.Ed25519.PublicKey.RISCV64
