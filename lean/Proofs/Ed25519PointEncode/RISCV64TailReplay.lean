import Proofs.Ed25519PointEncode.RISCV64TailArguments

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedPhase borrowedSegmentFromPermissions
  segmentFromLoadedText forwardEven)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Keccak256 (byteLength)

def FieldStage.firstChunk : FieldStage → Nat
  | .multiplyX => 21
  | .multiplyY => 25
  | .freezeX => 29
  | .freezeY => 32

def FieldStage.image : FieldStage → List (Array UInt8)
  | .multiplyX => encodeXImage
  | .multiplyY => encodeYImage
  | .freezeX => encodeFreezeXImage
  | .freezeY => encodeFreezeYImage

theorem FieldStage.chunkAt (stage : FieldStage) :
    stage.image = (instructions.drop stage.firstChunk).take stage.image.length := by
  cases stage <;> rfl

theorem FieldStage.decode (stage : FieldStage) (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < stage.image.length) : ChunkImageDecodeAt polyInstruction decodeChunk stage.image m n := by
  have endAt : stage.firstChunk + stage.image.length ≤ instructions.length := by
    cases stage <;> decide +kernel
  have inWhole : stage.firstChunk + n < instructions.length := by omega
  have member : stage.firstChunk + n ∈ checkedEd25519PointEncodeStarts := by
    rw [← Option.some.inj ed25519pointencodeDecodeStartsComplete]
    exact List.mem_range.mpr inWhole
  have agrees := ed25519pointencodeDecodeAtStarts m profile (stage.firstChunk + n) member
  have chunk : stage.image[n]! = instructions[stage.firstChunk + n]! := by
    rw [getElem!_pos instructions _ inWhole]
    have localBound : n < ((instructions.drop stage.firstChunk).take stage.image.length).length := by
      rw [← stage.chunkAt]
      exact bound
    calc
      stage.image[n]! = ((instructions.drop stage.firstChunk).take stage.image.length)[n]! :=
        congrArg (fun parcels : List (Array UInt8) => parcels[n]!) stage.chunkAt
      _ = instructions[stage.firstChunk + n] := by
        rw [getElem!_pos ((instructions.drop stage.firstChunk).take stage.image.length) n localBound, List.getElem_take, List.getElem_drop]
  unfold ChunkImageDecodeAt at agrees ⊢
  simpa only [chunk] using agrees

theorem FieldStage.fragment (stage : FieldStage) :
    checkFragment stage.image 0 stage.code = true := by
  cases stage <;> decide +kernel

theorem FieldStage.valid (stage : FieldStage) :
    (stage.image.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  cases stage <;> decide +kernel

theorem FieldStage.packed (stage : FieldStage) :
    ∀ parcel ∈ stage.image, ChunkPacked parcel := by
  cases stage <;> unfold ChunkPacked <;> decide +kernel

theorem FieldStage.dataEmpty (stage : FieldStage) (s : CPU) :
    dataEvents stage.code s = [] := by
  cases stage <;> rfl

set_option maxRecDepth 12000 in
theorem FieldStage.placement (stage : FieldStage) {base : Addr} {s : CPU}
    (text : CallerText encodeInstructions base 158 s) (even : base.toNat % 2 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 stage.offset) :
    SegmentAccess stage.image stage.code s (execute stage.code s) := by
  let pre := encodeInstructions.take stage.firstChunk
  let tail := encodeInstructions.drop (stage.firstChunk + stage.image.length)
  have decomposition : pre ++ stage.image ++ tail = encodeInstructions := by
    cases stage <;> decide +kernel
  have span : byteLength pre = stage.offset := by cases stage <;> decide +kernel
  have alignment : stage.offset % 2 = 0 := by cases stage <;> decide +kernel
  exact segmentFromLoadedText base pre stage.image tail stage.code
    (by rwa [span]) (pc.symm ▸ forwardEven base _ even alignment)
    (by rw [decomposition]; exact text.loaded)
    158 text.ram text.exec (by cases stage <;> decide +kernel) stage.packed
    (by simp [stage.dataEmpty]) (by simp [stage.dataEmpty])

theorem FieldStage.path (stage : FieldStage) {base : Addr} {scope : BorrowScope} {s : CPU}
    (text : CallerText encodeInstructions base 158 s) (even : base.toNat % 2 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 stage.offset) (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (execute stage.code s) :=
  borrowedSegmentFromPermissions (stage.placement text even pc) stage.fragment stage.valid stage.decode permissions

open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode observePolyCode_length borrowedSegment_observed)

theorem FieldStage.counted (stage : FieldStage) {base : Addr} {scope : BorrowScope} {s : CPU}
    (text : CallerText encodeInstructions base 158 s) (even : base.toNat % 2 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 stage.offset) (permissions : ScopedPermissions scope s.mem) :
    ∃ events, BorrowedSailTrace scope.protected s events (execute stage.code s) ∧ events.length ≤ 4 ∧ events = (observePolyCode stage.code s) := by
  refine ⟨_, borrowedSegment_observed (stage.placement text even pc) stage.fragment stage.valid stage.decode permissions, ?_, rfl⟩
  rw [observePolyCode_length]
  cases stage <;> decide

end Crypto.Ed25519.PointEncode.RISCV64
